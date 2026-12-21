import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WignerEntropy

noncomputable def amplitude : ℝ := 1 / 1000
noncomputable def coherence : ℝ := 9 / 10

def radial (q p : ℝ) : ℝ := q ^ 2 + p ^ 2

noncomputable def laguerreThree (r : ℝ) : ℝ := -1 + 6 * r - 6 * r ^ 2 + 4 / 3 * r ^ 3

noncomputable def crossThree (q p : ℝ) : ℝ :=
  (2 / Real.sqrt 3) * (q ^ 3 - 3 * q * p ^ 2)

noncomputable def selectedRatio (q p : ℝ) : ℝ :=
  (1 + amplitude ^ 2 * laguerreThree (radial q p) +
    2 * coherence * amplitude * crossThree q p) / (1 + amplitude ^ 2)

theorem crossThree_sq_le (q p : ℝ) :
    crossThree q p ^ 2 ≤ 4 / 3 * radial q p ^ 3 := by
  have hroot : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  rw [crossThree, mul_pow, div_pow, hroot, radial]
  nlinarith only [sq_nonneg (3 * q ^ 2 * p - p ^ 3)]

theorem selectedRatio_pos (q p : ℝ) : 0 < selectedRatio q p := by
  let r := radial q p
  let d := crossThree q p
  have hr : 0 ≤ r := by dsimp [r, radial]; positivity
  have hs := crossThree_sq_le q p
  change d ^ 2 ≤ 4 / 3 * r ^ 3 at hs
  have hfact : 0 ≤ (2 / 15 : ℝ) * (r - 30) ^ 2 * (r + 15) := by positivity
  have hlag : -1801 ≤ laguerreThree r - coherence * d ^ 2 := by
    unfold laguerreThree coherence
    nlinarith only [hfact, hs, hr]
  have hcross : 0 ≤ coherence * (amplitude * d + 1) ^ 2 := by
    unfold coherence
    positivity
  have hnum : 0 < 1 + amplitude ^ 2 * laguerreThree r + 2 * coherence * amplitude * d := by
    unfold coherence at hlag
    unfold amplitude coherence at hcross ⊢
    nlinarith only [hlag, hcross]
  exact div_pos hnum (by positivity)

theorem selectedRatio_le_exp (q p : ℝ) : selectedRatio q p ≤ Real.exp (radial q p) := by
  let r := radial q p
  let d := crossThree q p
  have hr : 0 ≤ r := by dsimp [r, radial]; positivity
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg _
  have hr3 : 0 ≤ r ^ 3 := pow_nonneg hr _
  have hs := crossThree_sq_le q p
  change d ^ 2 ≤ 4 / 3 * r ^ 3 at hs
  have hpoly : d ≤ r * (1 + r) := by
    by_contra! h
    have hh := (sq_lt_sq₀ (show 0 ≤ r * (1 + r) by positivity)
      (lt_of_le_of_lt (by positivity) h).le).2 h
    nlinarith only [hh, hs, hr2, hr3, sq_nonneg (r ^ 2)]
  have hnum : 1 + amplitude ^ 2 * laguerreThree r + 2 * coherence * amplitude * d ≤
      1 + r + r ^ 2 / 2 + r ^ 3 / 6 := by
    unfold amplitude coherence laguerreThree
    nlinarith only [hpoly, hr, hr2, hr3]
  have hsum := Real.sum_le_exp_of_nonneg hr 4
  have hexp : 1 + r + r ^ 2 / 2 + r ^ 3 / 6 ≤ Real.exp r := by
    convert hsum using 1
    norm_num [Finset.sum_range_succ]
  have hden : 1 ≤ 1 + amplitude ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
  have he : 0 ≤ Real.exp r := Real.exp_nonneg _
  unfold selectedRatio
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 1 + amplitude ^ 2)).2
  calc
    _ ≤ Real.exp r := hnum.trans hexp
    _ ≤ Real.exp r * (1 + amplitude ^ 2) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hden he

end WignerEntropy
