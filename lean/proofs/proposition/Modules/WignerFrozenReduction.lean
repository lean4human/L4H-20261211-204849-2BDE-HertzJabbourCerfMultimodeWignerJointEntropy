import WavefunctionWigner
import WignerRatio

open MeasureTheory

namespace WignerEntropy

abbrev OneMode := Fin 1 → ℝ

noncomputable def modeEquiv : OneMode ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

noncomputable def phaseEquiv : OneMode × OneMode ≃ᵐ ℝ × ℝ :=
  modeEquiv.prodCongr modeEquiv

theorem modePreserves : MeasurePreserving modeEquiv volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

theorem phasePreserves : MeasurePreserving phaseEquiv volume volume :=
  modePreserves.prod modePreserves

noncomputable def weight (j : ℕ) : ℝ :=
  if j = 0 then (1 + coherence) / 2 else if j = 1 then (1 - coherence) / 2 else 0

noncomputable def waveSelected (j : ℕ) (x : OneMode) : ℂ :=
  (Wigner2BDE.wave (if j = 0 then amplitude else -amplitude) (x 0) : ℂ)

theorem weight_nonneg (j : ℕ) : 0 ≤ weight j := by
  unfold weight coherence
  split_ifs <;> norm_num

theorem sum_weight : ∑' j, weight j = 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [weight, coherence, Finset.sum_range_succ]
  · intro j hj
    have h := Finset.mem_range.not.mp hj
    simp [weight, show j ≠ 0 by omega, show j ≠ 1 by omega]

theorem weight_summable : Summable weight :=
  summable_of_ne_finset_zero (s := Finset.range 2) (by
    intro j hj
    have h := Finset.mem_range.not.mp hj
    simp [weight, show j ≠ 0 by omega, show j ≠ 1 by omega])

theorem waveSelected_measurable (j : ℕ) : Measurable (waveSelected j) := by
  have h : Measurable (fun x : ℝ =>
      Wigner2BDE.wave (if j = 0 then amplitude else -amplitude) x) := by
    unfold Wigner2BDE.wave Wigner2BDE.vacuum Wigner2BDE.cubic
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp
    (h.comp (measurable_pi_apply (0 : Fin 1)))

theorem waveSelected_normalized (j : ℕ) :
    Integrable (fun x : OneMode => ‖waveSelected j x‖ ^ (2 : ℕ)) volume ∧
      (∫ x : OneMode, ‖waveSelected j x‖ ^ (2 : ℕ)) = 1 := by
  let t := if j = 0 then amplitude else -amplitude
  have h := Wigner2BDE.wave_normalized t
  exact ⟨modePreserves.integrable_comp_of_integrable h.1,
    (modePreserves.integral_comp' (g := fun x : ℝ => ‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ))).trans h.2⟩

noncomputable def frozenPure (ψ : OneMode → ℂ) (x p : OneMode) : ℝ :=
  (∫ y : OneMode,
      Complex.exp (-Complex.I * Complex.ofReal (∑ i : Fin 1, p i * y i)) *
        ψ (fun i => x i + y i / 2) * star (ψ (fun i => x i - y i / 2))).re / (2 * Real.pi)

noncomputable def frozenMix (z : OneMode × OneMode) : ℝ :=
  ∑' j, weight j * frozenPure (waveSelected j) z.1 z.2

theorem frozenPure_eq (j : ℕ) (x p : OneMode) :
    frozenPure (waveSelected j) x p =
      Wigner2BDE.pure (Wigner2BDE.wave (if j = 0 then amplitude else -amplitude)) (x 0) (p 0) := by
  unfold frozenPure Wigner2BDE.pure
  congr 2
  let t := if j = 0 then amplitude else -amplitude
  let kernel := fun y : ℝ => Complex.exp (-Complex.I * Complex.ofReal (p 0 * y)) *
      (Wigner2BDE.wave t (x 0 + y / 2) : ℂ) * star (Wigner2BDE.wave t (x 0 - y / 2) : ℂ)
  have hfun :
      (fun y : OneMode =>
        Complex.exp (-Complex.I * Complex.ofReal (∑ i : Fin 1, p i * y i)) *
          waveSelected j (fun i => x i + y i / 2) *
          star (waveSelected j (fun i => x i - y i / 2))) = fun y => kernel (modeEquiv y) := by
    funext y
    simp [waveSelected, kernel, modeEquiv, t]
  rw [hfun]
  exact modePreserves.integral_comp' (g := kernel)

noncomputable def selectedDensity (z : ℝ × ℝ) : ℝ :=
  (Real.pi)⁻¹ * Real.exp (-radial z.1 z.2) * selectedRatio z.1 z.2

theorem frozenMix_eq (z : OneMode × OneMode) :
    frozenMix z = selectedDensity (phaseEquiv z) := by
  unfold frozenMix
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, frozenPure_eq]
    have h := Wigner2BDE.mixture_formula amplitude coherence (z.1 0) (z.2 0)
    simp [weight]
    rw [h]
    change _ = selectedDensity (z.1 0, z.2 0)
    unfold selectedDensity selectedRatio Wigner2BDE.vacuumDensity Wigner2BDE.radial
      Wigner2BDE.radius Wigner2BDE.angular radial laguerreThree crossThree
    ring
  · intro j hj
    have h := Finset.mem_range.not.mp hj
    simp [weight, show j ≠ 0 by omega, show j ≠ 1 by omega]

theorem selectedDensity_pos (z : ℝ × ℝ) : 0 < selectedDensity z := by
  unfold selectedDensity
  exact mul_pos (mul_pos (inv_pos.mpr Real.pi_pos) (Real.exp_pos _)) (selectedRatio_pos _ _)

end WignerEntropy
