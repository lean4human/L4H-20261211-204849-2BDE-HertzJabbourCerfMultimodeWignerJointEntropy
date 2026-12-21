import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory

namespace WignerEntropy

noncomputable def cubic (u : ℝ) : ℝ := u + u ^ 2 / 2 - u ^ 3 / 6

/-- The third-degree Taylor polynomial at one is a global lower bound. -/
theorem cubic_le_mul_log {x : ℝ} (hx : 0 < x) :
    cubic (x - 1) ≤ x * Real.log x := by
  let slope (t : ℝ) : ℝ := Real.log t - (t - 1) + (t - 1) ^ 2 / 2
  let gap (t : ℝ) : ℝ := t * Real.log t - cubic (t - 1)
  have hs (t : ℝ) (ht : 0 < t) :
      HasDerivAt slope ((t - 1) ^ 2 / t) t := by
    have hlin := (hasDerivAt_id t).sub_const (1 : ℝ)
    convert ((Real.hasDerivAt_log ht.ne').sub hlin).add
      ((hlin.pow 2).div_const 2) using 1
    · funext y
      simp [slope, Pi.sub_apply, Pi.add_apply]
    · simp only [id_eq, Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
      field_simp [ht.ne']; ring
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt gap (slope t) t := by
    have hlin := (hasDerivAt_id t).sub_const (1 : ℝ)
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hlin.add ((hlin.pow 2).div_const 2)).sub ((hlin.pow 3).div_const 6)) using 1
    · unfold gap cubic
      rfl
    · unfold slope
      simp only [id_eq]
      field_simp [ht.ne']; ring
  have hsmono : MonotoneOn slope (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hs t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hs t (by simpa using ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : 0 < t := by simpa using ht
        rw [(hs t ht').deriv]
        positivity)
  have hsone : slope 1 = 0 := by simp [slope]
  have hgone : gap 1 = 0 := by simp [gap, cubic]
  have hgap : 0 ≤ gap x := by
    rcases le_total x 1 with h | h
    · have hanti : AntitoneOn gap (Ioc 0 1) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc 0 1)
          (fun t ht => (hg t ht.1).continuousAt.continuousWithinAt)
          (fun t ht => (hg t ((interior_subset ht : t ∈ Ioc (0 : ℝ) 1).1)).hasDerivWithinAt)
          (fun t ht => by
            have ht' : t ∈ Ioc (0 : ℝ) 1 := interior_subset ht
            simpa only [hsone] using hsmono ht'.1 (by norm_num) ht'.2)
      simpa only [hgone] using hanti ⟨hx, h⟩ (by norm_num : (1 : ℝ) ∈ Ioc 0 1) h
    · have hmono : MonotoneOn gap (Ici 1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 1)
          (fun t ht => (hg t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
          (fun t ht => (hg t (zero_lt_one.trans_le (interior_subset ht : t ∈ Ici 1))).hasDerivWithinAt)
          (fun t ht => by
            have ht' : t ∈ Ici (1 : ℝ) := interior_subset ht
            have hpos : t ∈ Ioi (0 : ℝ) := mem_Ioi.mpr (zero_lt_one.trans_le (mem_Ici.mp ht'))
            simpa only [hsone] using hsmono (by norm_num) hpos ht')
      simpa only [hgone] using hmono (by simp : (1 : ℝ) ∈ Ici 1) h h
  exact sub_nonneg.mp hgap

theorem wigner_polynomial_bound {a g r : ℝ} (ha : 0 < a) (hg : 0 < g) :
    (a * Real.exp (-r) * g) * Real.log (a / (a * Real.exp (-r) * g)) ≤
      a * Real.exp (-r) * (r * g - cubic (g - 1)) := by
  have he := Real.exp_pos (-r)
  have hlog : Real.log (a / (a * Real.exp (-r) * g)) = r - Real.log g := by
    rw [Real.log_div ha.ne' (mul_ne_zero (mul_ne_zero ha.ne' he.ne') hg.ne'),
      Real.log_mul (mul_ne_zero ha.ne' he.ne') hg.ne',
      Real.log_mul ha.ne' he.ne', Real.log_exp]
    ring
  rw [hlog]
  calc
    _ = a * Real.exp (-r) * (r * g - g * Real.log g) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left (cubic_le_mul_log hg) _)
        (mul_nonneg ha.le he.le)

/-- The moment bound yields a strict statement about the frozen extended integral. -/
theorem certificate_of_moments {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (v radius ratio : α → ℝ) (a : ℝ) (ha : 0 < a)
    (hv : ∀ x, v x = a * Real.exp (-radius x))
    (hratio : ∀ x, 0 < ratio x)
    (hcap : ∀ x, v x * ratio x ≤ a)
    (hdom : Integrable (fun x => v x * (radius x * ratio x - cubic (ratio x - 1))) μ)
    (hmean : (∫ x, v x * (radius x * ratio x - cubic (ratio x - 1)) ∂μ) < 1) :
    (∫⁻ x, ENNReal.ofReal (v x * ratio x * Real.log (a / (v x * ratio x))) ∂μ) < 1 := by
  have hbound (x : α) :
      v x * ratio x * Real.log (a / (v x * ratio x)) ≤
        v x * (radius x * ratio x - cubic (ratio x - 1)) := by
    rw [hv x]
    exact wigner_polynomial_bound ha (hratio x)
  have hnonneg (x : α) :
      0 ≤ v x * ratio x * Real.log (a / (v x * ratio x)) := by
    have hvp : 0 < v x * ratio x := by
      rw [hv x]
      exact mul_pos (mul_pos ha (Real.exp_pos _)) (hratio x)
    exact mul_nonneg hvp.le (Real.log_nonneg ((le_div_iff₀ hvp).2 (by simpa using hcap x)))
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (v x * (radius x * ratio x - cubic (ratio x - 1))) ∂μ :=
      lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (hbound x))
    _ = ENNReal.ofReal (∫ x, v x * (radius x * ratio x - cubic (ratio x - 1)) ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hdom
        (Eventually.of_forall (fun x => (hnonneg x).trans (hbound x)))).symm
    _ < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hmean

/-- Rational upper bound from the moments in He, arXiv:2609.13312v2, Appendix B.1. -/
theorem selected_witness_moment_bound :
    let t : ℝ := 1 / 1000
    let s : ℝ := 9 / 10
    let a := t ^ 2
    1 + 6 * a / (1 + a) -
        ((16 * s ^ 2 * a + 244 * a ^ 2) / (1 + a) ^ 2 / 2 -
          (2976 * s ^ 2 * a ^ 2 + 173392 * a ^ 3) / (1 + a) ^ 3 / 6) <
      1 - 479 / 1000000000 := by
  norm_num

end WignerEntropy
