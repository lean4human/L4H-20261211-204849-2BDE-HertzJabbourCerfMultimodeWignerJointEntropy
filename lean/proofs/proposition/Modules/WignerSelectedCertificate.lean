import WignerPolynomialMoments
import WignerFrozenReduction

open MeasureTheory

namespace WignerEntropy

noncomputable section

def HasGaussianMean (p : ℝ × ℝ → ℝ) (c : ℝ) : Prop :=
  Integrable (fun z => vacuumGaussian z * p z) volume ∧
    (∫ z, vacuumGaussian z * p z) = c

theorem HasGaussianMean.congr {p q : ℝ × ℝ → ℝ} {c : ℝ}
    (hp : HasGaussianMean p c) (h : ∀ z, p z = q z) : HasGaussianMean q c := by
  simpa only [← funext h] using hp

theorem HasGaussianMean.add {p q : ℝ × ℝ → ℝ} {c d : ℝ}
    (hp : HasGaussianMean p c) (hq : HasGaussianMean q d) :
    HasGaussianMean (fun z => p z + q z) (c + d) := by
  have h : (fun z => vacuumGaussian z * (p z + q z)) =
      (fun z => vacuumGaussian z * p z + vacuumGaussian z * q z) :=
    funext fun z => mul_add _ _ _
  unfold HasGaussianMean
  rw [h, integral_add hp.1 hq.1, hp.2, hq.2]
  exact ⟨hp.1.add hq.1, rfl⟩

theorem HasGaussianMean.scale {p : ℝ × ℝ → ℝ} {c : ℝ}
    (hp : HasGaussianMean p c) (s : ℝ) :
    HasGaussianMean (fun z => s * p z) (s * c) := by
  have h : (fun z => vacuumGaussian z * (s * p z)) =
      (fun z => s * (vacuumGaussian z * p z)) := funext fun z => by ring
  unfold HasGaussianMean
  rw [h, integral_const_mul, hp.2]
  exact ⟨hp.1.const_mul s, rfl⟩

def mixA : ℝ := amplitude ^ 2 / (3 * (1 + amplitude ^ 2))

def mixB : ℝ := (4 * coherence * amplitude / Real.sqrt 3) / (1 + amplitude ^ 2)

def g (z : ℝ × ℝ) : ℝ := selectedRatio z.1 z.2

theorem g_sub_one (z : ℝ × ℝ) :
    g z - 1 = mixA * scaledLaguerre z + mixB * angular z := by
  unfold g selectedRatio mixA mixB scaledLaguerre radius angular crossThree
  have hd : 1 + amplitude ^ 2 ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem moment_u : HasGaussianMean (fun z => g z - 1) 0 := by
  have h := (HasGaussianMean.add (HasGaussianMean.scale moment_h mixA)
    (HasGaussianMean.scale moment_c mixB)).congr (fun z => (g_sub_one z).symm)
  simpa only [mul_zero, add_zero] using h

theorem moment_u2 :
    HasGaussianMean (fun z => (g z - 1) ^ 2) (mixA ^ 2 * 2196 + mixB ^ 2 * 3) := by
  have h := ((HasGaussianMean.scale moment_h2 (mixA ^ 2)).add
    (HasGaussianMean.scale moment_hC (2 * mixA * mixB))).add
    (HasGaussianMean.scale moment_c2 (mixB ^ 2))
  simpa only [mul_zero, add_zero] using
    (h.congr (q := fun z => (g z - 1) ^ 2) (fun z => by rw [g_sub_one]; ring))

theorem moment_u3 :
    HasGaussianMean (fun z => (g z - 1) ^ 3)
      (mixA ^ 3 * 4681584 + 3 * mixA * mixB ^ 2 * 558) := by
  have h := (((HasGaussianMean.scale moment_h3 (mixA ^ 3)).add
    (HasGaussianMean.scale moment_h2C (3 * mixA ^ 2 * mixB))).add
    (HasGaussianMean.scale moment_hC2 (3 * mixA * mixB ^ 2))).add
    (HasGaussianMean.scale moment_c3 (mixB ^ 3))
  simpa only [mul_zero, add_zero] using
    (h.congr (q := fun z => (g z - 1) ^ 3) (fun z => by rw [g_sub_one]; ring))

theorem moment_rg :
    HasGaussianMean (fun z => radius z * g z) (1 + mixA * 18) := by
  have h := ((HasGaussianMean.add moment_r (HasGaussianMean.scale moment_rH mixA))).add
    (HasGaussianMean.scale moment_rC mixB)
  have hr (z : ℝ × ℝ) : g z = 1 + mixA * scaledLaguerre z + mixB * angular z := by
    linarith only [g_sub_one z]
  simpa only [mul_zero, add_zero] using
    (h.congr (q := fun z => radius z * g z) (fun z => by rw [hr]; ring))

theorem polynomial_mean :
    HasGaussianMean (fun z => radius z * g z - cubic (g z - 1))
      (1 + mixA * 18 - (mixA ^ 2 * 2196 + mixB ^ 2 * 3) / 2 +
        (mixA ^ 3 * 4681584 + 3 * mixA * mixB ^ 2 * 558) / 6) := by
  have h := ((moment_rg.add (moment_u.scale (-1))).add (moment_u2.scale (-1 / 2))).add
    (moment_u3.scale (1 / 6))
  convert h.congr (q := fun z => radius z * g z - cubic (g z - 1))
    (fun z => by unfold cubic; ring) using 1
  ring

theorem polynomial_mean_lt :
    1 + mixA * 18 - (mixA ^ 2 * 2196 + mixB ^ 2 * 3) / 2 +
      (mixA ^ 3 * 4681584 + 3 * mixA * mixB ^ 2 * 558) / 6 < 1 := by
  have hx : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : mixB ^ 2 = (4 * coherence * amplitude) ^ 2 /
      (3 * (1 + amplitude ^ 2) ^ 2) := by
    unfold mixB
    rw [div_pow, div_pow, hx, div_div]
  rw [hs]
  norm_num [mixA, amplitude, coherence]

theorem selected_lintegral_lt_one :
    (∫⁻ z : ℝ × ℝ,
      ENNReal.ofReal (selectedDensity z * Real.log (Real.pi⁻¹ / selectedDensity z))) < 1 := by
  have hd (z : ℝ × ℝ) : selectedDensity z = vacuumGaussian z * g z := by
    unfold selectedDensity vacuumGaussian g radial
    ring
  simp_rw [hd]
  apply certificate_of_moments vacuumGaussian radius g (Real.pi)⁻¹ (inv_pos.mpr Real.pi_pos)
  · intro z
    unfold vacuumGaussian radius radial
    ring
  · intro z
    exact selectedRatio_pos _ _
  · intro z
    have h := selectedRatio_le_exp z.1 z.2
    change g z ≤ Real.exp (radius z) at h
    have he : 0 ≤ (Real.pi)⁻¹ * Real.exp (-radius z) := by positivity
    have hvol : vacuumGaussian z = (Real.pi)⁻¹ * Real.exp (-radius z) := by
      unfold vacuumGaussian radius radial
      ring
    rw [hvol]
    calc
      _ ≤ (Real.pi)⁻¹ * Real.exp (-radius z) * Real.exp (radius z) :=
        mul_le_mul_of_nonneg_left h he
      _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · exact polynomial_mean.1
  · rw [polynomial_mean.2]
    exact polynomial_mean_lt

end
end WignerEntropy
