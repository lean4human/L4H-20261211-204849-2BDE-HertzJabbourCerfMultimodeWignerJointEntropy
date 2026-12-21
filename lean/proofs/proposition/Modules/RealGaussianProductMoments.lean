import GaussianMoments
import Mathlib.MeasureTheory.Integral.Prod

/-!
Real Gaussian moments for 2BDE

The one-dimensional recurrence comes from GaussianMoments at a = 1, p = 0.
The product moments use Lebesgue volume on ℝ × ℝ.
-/

open MeasureTheory
open scoped BigOperators

namespace Wigner2BDE

noncomputable section

def realGaussianMonomial (k : ℕ) (x : ℝ) : ℝ :=
  x ^ k * Real.exp (-(x ^ 2))

def realGaussianMoment (k : ℕ) : ℝ :=
  ∫ x : ℝ, realGaussianMonomial k x

theorem integrable_realGaussianMonomial (k : ℕ) :
    Integrable (realGaussianMonomial k) (volume : Measure ℝ) := by
  change Integrable (fun x : ℝ => x ^ k * Real.exp (-(x ^ 2))) volume
  simpa only [Real.rpow_natCast, neg_one_mul, neg_mul, one_mul] using
    (integrable_rpow_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
      (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))

theorem ofReal_realGaussianMoment (k : ℕ) :
    (realGaussianMoment k : ℂ) = moment 1 0 k := by
  rw [realGaussianMoment, ← integral_complex_ofReal, moment]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp [realGaussianMonomial, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_exp, Complex.ofReal_neg, monomial, kernel]

@[simp] theorem realGaussianMoment_zero :
    realGaussianMoment 0 = Real.sqrt Real.pi := by
  apply Complex.ofReal_injective
  rw [ofReal_realGaussianMoment, moment_zero 1 0 one_pos]
  norm_num

@[simp] theorem realGaussianMoment_one : realGaussianMoment 1 = 0 := by
  apply Complex.ofReal_injective
  rw [ofReal_realGaussianMoment]
  simpa using moment_step 1 0 one_pos 0

theorem realGaussianMoment_step (k : ℕ) :
    realGaussianMoment (k + 2) = ((k : ℝ) + 1) * realGaussianMoment k / 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp only [ofReal_realGaussianMoment]
  have h := moment_step 1 0 one_pos (k + 1)
  simpa [Nat.cast_add, add_assoc] using h

theorem realGaussianMoment_odd (n : ℕ) : realGaussianMoment (2 * n + 1) = 0 := by
  induction n with
  | zero => exact realGaussianMoment_one
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      realGaussianMoment_step, ih, mul_zero, zero_div]

/-- The coefficient of √π in the even moment of order 2n. -/
def gaussianEvenCoefficient (n : ℕ) : ℝ :=
  ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ))

private theorem gaussianEvenCoefficient_succ (n : ℕ) :
    gaussianEvenCoefficient (n + 1) =
      (2 * (n : ℝ) + 1) * gaussianEvenCoefficient n / 2 := by
  unfold gaussianEvenCoefficient
  rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
    Nat.factorial_succ (2 * n + 1), Nat.factorial_succ (2 * n), Nat.factorial_succ n,
    pow_succ]
  push_cast
  have hn : (n.factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have hp : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have hs : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn, hp, hs]
  ring

theorem realGaussianMoment_even (n : ℕ) :
    realGaussianMoment (2 * n) = Real.sqrt Real.pi * gaussianEvenCoefficient n := by
  induction n with
  | zero => simp [gaussianEvenCoefficient]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      realGaussianMoment_step, ih, gaussianEvenCoefficient_succ]
    push_cast
    ring

/-- The coefficient of √π for every monomial degree. -/
def gaussianCoefficient (k : ℕ) : ℝ :=
  if k % 2 = 0 then gaussianEvenCoefficient (k / 2) else 0

theorem realGaussianMoment_eq (k : ℕ) :
    realGaussianMoment k = Real.sqrt Real.pi * gaussianCoefficient k := by
  by_cases hk : k % 2 = 0
  · unfold gaussianCoefficient
    rw [ite_eq_left hk]
    calc
      realGaussianMoment k = realGaussianMoment (2 * (k / 2)) := by
        congr 1
        omega
      _ = _ := realGaussianMoment_even (k / 2)
  · unfold gaussianCoefficient
    rw [ite_eq_right hk, mul_zero]
    calc
      realGaussianMoment k = realGaussianMoment (2 * (k / 2) + 1) := by
        congr 1
        omega
      _ = 0 := realGaussianMoment_odd (k / 2)

/-- A monomial integrated against the vacuum Gaussian density on phase space. -/
def phaseGaussianMonomial (i j : ℕ) (z : ℝ × ℝ) : ℝ :=
  z.1 ^ i * z.2 ^ j * (Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) / Real.pi)

private theorem phaseGaussianMonomial_factor (i j : ℕ) (z : ℝ × ℝ) :
    phaseGaussianMonomial i j z =
      realGaussianMonomial i z.1 * realGaussianMonomial j z.2 / Real.pi := by
  unfold phaseGaussianMonomial realGaussianMonomial
  rw [neg_add, Real.exp_add]
  ring

theorem integrable_phaseGaussianMonomial (i j : ℕ) :
    Integrable (phaseGaussianMonomial i j) (volume : Measure (ℝ × ℝ)) := by
  rw [show phaseGaussianMonomial i j = (fun z => realGaussianMonomial i z.1 * realGaussianMonomial j z.2 / Real.pi) from funext (phaseGaussianMonomial_factor i j)]
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact ((integrable_realGaussianMonomial i).mul_prod
    (integrable_realGaussianMonomial j)).div_const Real.pi

theorem integral_phaseGaussianMonomial (i j : ℕ) :
    (∫ z : ℝ × ℝ, phaseGaussianMonomial i j z) =
      gaussianCoefficient i * gaussianCoefficient j := by
  simp_rw [phaseGaussianMonomial_factor]
  rw [Measure.volume_eq_prod ℝ ℝ, integral_div, integral_prod_mul]
  change realGaussianMoment i * realGaussianMoment j / Real.pi = _
  rw [realGaussianMoment_eq i, realGaussianMoment_eq j]
  calc
    _ = (Real.sqrt Real.pi) ^ 2 *
        (gaussianCoefficient i * gaussianCoefficient j) / Real.pi := by ring
    _ = _ := by
      rw [Real.sq_sqrt Real.pi_pos.le]
      exact mul_div_cancel_left₀ _ Real.pi_ne_zero

theorem integrable_phaseGaussian_finsetSum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (i j : ι → ℕ) :
    Integrable (fun z : ℝ × ℝ => ∑ k ∈ s, c k * phaseGaussianMonomial (i k) (j k) z)
      (volume : Measure (ℝ × ℝ)) :=
  integrable_finsetSum s fun k _ => (integrable_phaseGaussianMonomial (i k) (j k)).const_mul (c k)

theorem integral_phaseGaussian_finsetSum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (i j : ι → ℕ) :
    (∫ z : ℝ × ℝ, ∑ k ∈ s, c k * phaseGaussianMonomial (i k) (j k) z) =
      ∑ k ∈ s, c k * (gaussianCoefficient (i k) * gaussianCoefficient (j k)) := by
  rw [integral_finsetSum s (fun k _ =>
    (integrable_phaseGaussianMonomial (i k) (j k)).const_mul (c k))]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, integral_phaseGaussianMonomial]

/-- Integrability and the exact evaluation in the factored form used by polynomial
upper bounds for the Wigner entropy integrand. -/
theorem phaseGaussian_polynomial_integral {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (i j : ι → ℕ) :
    let f := fun z : ℝ × ℝ =>
      (∑ k ∈ s, c k * z.1 ^ (i k) * z.2 ^ (j k)) *
        (Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) / Real.pi)
    Integrable f (volume : Measure (ℝ × ℝ)) ∧
      (∫ z, f z) = ∑ k ∈ s, c k * (gaussianCoefficient (i k) * gaussianCoefficient (j k)) := by
  dsimp only
  have hfactor :
      (fun z : ℝ × ℝ =>
        (∑ k ∈ s, c k * z.1 ^ (i k) * z.2 ^ (j k)) *
          (Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) / Real.pi)) =
      (fun z : ℝ × ℝ => ∑ k ∈ s, c k * phaseGaussianMonomial (i k) (j k) z) := by
    funext z
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    unfold phaseGaussianMonomial
    ring
  rw [hfactor]
  exact ⟨integrable_phaseGaussian_finsetSum s c i j, integral_phaseGaussian_finsetSum s c i j⟩

end
end Wigner2BDE
