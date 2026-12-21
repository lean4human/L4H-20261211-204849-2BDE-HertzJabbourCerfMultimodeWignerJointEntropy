import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

open MeasureTheory

noncomputable def Wigner2BDE.kernel (a p y : ℝ) : ℂ :=
  Complex.exp (-(a : ℂ) * (y : ℂ)^2 - Complex.I * (p : ℂ) * (y : ℂ))

noncomputable def Wigner2BDE.monomial (a p : ℝ) (k : ℕ) (y : ℝ) : ℂ :=
  (y : ℂ)^k * Wigner2BDE.kernel a p y

noncomputable def Wigner2BDE.moment (a p : ℝ) (k : ℕ) : ℂ :=
  ∫ y : ℝ, Wigner2BDE.monomial a p k y

theorem Wigner2BDE.integrable_monomial (a p : ℝ) (ha : 0 < a) (k : ℕ) :
    Integrable (Wigner2BDE.monomial a p k) := by
  have hreal : Integrable (fun y : ℝ => y ^ k * Real.exp (-a * y ^ 2)) := by
    simpa only [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := a) ha
        (s := (k : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  apply (integrable_norm_iff (by
    unfold Wigner2BDE.monomial Wigner2BDE.kernel
    fun_prop)).mp
  convert hreal.norm using 1
  funext y
  have hre : (-(a : ℂ) * (y : ℂ)^2 - Complex.I * (p : ℂ) * (y : ℂ)).re =
      -a * y^2 := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
    ring
  rw [Wigner2BDE.monomial, Wigner2BDE.kernel, norm_mul, Complex.norm_exp, hre,
    norm_pow, Complex.norm_real, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Wigner2BDE.hasDerivAt_kernel (a p y : ℝ) :
    HasDerivAt (Wigner2BDE.kernel a p)
      ((-2 * (a : ℂ) * (y : ℂ) - Complex.I * (p : ℂ)) *
        Wigner2BDE.kernel a p y) y := by
  have h :=
    (((hasDerivAt_pow 2 (y : ℂ)).const_mul (-(a : ℂ))).sub
      ((hasDerivAt_id' (x := (y : ℂ))).const_mul
        (Complex.I * (p : ℂ)))).cexp.comp_ofReal
  convert h using 1
  · funext z
    simp only [Wigner2BDE.kernel, Pi.sub_apply]
  · simp only [Wigner2BDE.kernel, Pi.sub_apply, Nat.reduceSubDiff, pow_one,
      Nat.cast_ofNat, mul_one]
    ring

theorem Wigner2BDE.moment_zero (a p : ℝ) (ha : 0 < a) :
    Wigner2BDE.moment a p 0 =
      ((Real.sqrt (Real.pi / a) * Real.exp (-p^2 / (4*a)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (a : ℂ))
    (by simpa using ha) (-(p : ℂ))
  have hk : ∀ y : ℝ, Wigner2BDE.monomial a p 0 y =
      Complex.exp (Complex.I * (-(p : ℂ)) * (y : ℂ)) *
        Complex.exp (-(a : ℂ) * (y : ℂ)^2) := by
    intro y
    rw [← Complex.exp_add]
    simp only [Wigner2BDE.monomial, Wigner2BDE.kernel, pow_zero, one_mul]
    congr 1
    ring
  have hs : ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) =
      (Real.sqrt (Real.pi / a) : ℂ) := by
    rw [Real.sqrt_eq_rpow,
      Complex.ofReal_cpow (div_nonneg Real.pi_pos.le ha.le)]
    push_cast; norm_num
  unfold Wigner2BDE.moment
  simp_rw [hk]
  rw [h, hs, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast
  ring

theorem Wigner2BDE.moment_step (a p : ℝ) (ha : 0 < a) (k : ℕ) :
    Wigner2BDE.moment a p (k + 1) =
      ((k : ℂ) * Wigner2BDE.moment a p (k - 1) -
        Complex.I * (p : ℂ) * Wigner2BDE.moment a p k) / (2 * (a : ℂ)) := by
  let u : ℝ → ℂ := fun y => (y : ℂ)^k
  let du : ℝ → ℂ := fun y => (k : ℂ) * (y : ℂ)^(k - 1)
  let v : ℝ → ℂ := Wigner2BDE.kernel a p
  let dv : ℝ → ℂ := fun y =>
    (-2 * (a : ℂ) * (y : ℂ) - Complex.I * (p : ℂ)) * v y
  have hu : ∀ y : ℝ, HasDerivAt u (du y) y := by
    intro y
    simpa [u, du] using (hasDerivAt_pow k (y : ℂ)).comp_ofReal
  have hv : ∀ y : ℝ, HasDerivAt v (dv y) y := by
    intro y
    exact Wigner2BDE.hasDerivAt_kernel a p y
  have hleft : (fun y => u y * dv y) = fun y =>
      (-2 * (a : ℂ)) * Wigner2BDE.monomial a p (k + 1) y -
        (Complex.I * (p : ℂ)) * Wigner2BDE.monomial a p k y := by
    funext y
    simp only [u, dv, v, Wigner2BDE.monomial, pow_succ]
    ring
  have hright : (fun y => du y * v y) =
      fun y => (k : ℂ) * Wigner2BDE.monomial a p (k - 1) y := by
    funext y
    simp only [du, v, Wigner2BDE.monomial]
    ring
  have hmono := Wigner2BDE.integrable_monomial a p ha
  have hl₁ := (hmono (k + 1)).const_mul (-2 * (a : ℂ))
  have hl₂ := (hmono k).const_mul (Complex.I * (p : ℂ))
  have hr := (hmono (k - 1)).const_mul (k : ℂ)
  have hIntLeft : Integrable (fun y => u y * dv y) := by
    rw [hleft]
    exact hl₁.sub hl₂
  have hIntRight : Integrable (fun y => du y * v y) := by
    rw [hright]
    exact hr
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (u' := du) (v := v) (v' := dv)
    (fun y _ => hu y) (fun y _ => hv y)
    hIntLeft hIntRight (hmono k)
  change (∫ y : ℝ, u y * dv y) = -(∫ y : ℝ, du y * v y) at hibp
  rw [hleft, hright, integral_sub hl₁ hl₂,
    integral_const_mul, integral_const_mul, integral_const_mul] at hibp
  change (-2 * (a : ℂ)) * Wigner2BDE.moment a p (k + 1) -
    (Complex.I * (p : ℂ)) * Wigner2BDE.moment a p k =
      -((k : ℂ) * Wigner2BDE.moment a p (k - 1)) at hibp
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  apply (eq_div_iff (mul_ne_zero (by norm_num) ha')).2
  linear_combination -hibp

noncomputable def Wigner2BDE.quarterCoeff (p : ℝ) (k : ℕ) : ℂ :=
  match k with
  | 0 => 1
  | 1 => -2 * Complex.I * (p : ℂ)
  | 2 => (2 - 4*p^2 : ℝ)
  | 3 => Complex.I * (8*p^3 - 12*p : ℝ)
  | 4 => (12 - 48*p^2 + 16*p^4 : ℝ)
  | 5 => Complex.I * (-120*p + 160*p^3 - 32*p^5 : ℝ)
  | 6 => (120 - 720*p^2 + 480*p^4 - 64*p^6 : ℝ)
  | _ => 0

theorem Wigner2BDE.quarterMoments (p : ℝ) (k : ℕ) (hk : k ≤ 6) :
    Wigner2BDE.moment (1/4) p k =
      Wigner2BDE.quarterCoeff p k * Wigner2BDE.moment (1/4) p 0 := by
  have hstep (j : ℕ) :
      Wigner2BDE.moment (1/4) p (j+1) =
        2 * ((j : ℂ) * Wigner2BDE.moment (1/4) p (j-1) -
          Complex.I * (p : ℂ) * Wigner2BDE.moment (1/4) p j) := by
    rw [Wigner2BDE.moment_step _ _ (by norm_num)]
    push_cast
    ring
  have h1 := hstep 0
  have h2 := hstep 1
  have h3 := hstep 2
  have h4 := hstep 3
  have h5 := hstep 4
  have h6 := hstep 5
  norm_num at h1 h2 h3 h4 h5 h6
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hI, neg_one_mul]
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hI]; norm_num
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, hI4, one_mul]
  have hI6 : Complex.I ^ 6 = -1 := by rw [show (6 : ℕ) = 2 * 3 by decide, pow_mul, hI]; norm_num
  interval_cases k <;> simp only [h1, h2, h3, h4, h5, h6, Wigner2BDE.quarterCoeff] <;>
    push_cast <;> ring_nf <;> (try simp only [hI, hI3, hI4, hI5, hI6]; ring)

theorem Wigner2BDE.moment_quarter_zero (p : ℝ) :
    Wigner2BDE.moment (1/4) p 0 =
      ((2 * Real.sqrt Real.pi * Real.exp (-p^2) : ℝ) : ℂ) := by
  rw [Wigner2BDE.moment_zero _ _ (by norm_num)]
  have hs : Real.sqrt (Real.pi / (1/4)) = 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1/4) = 4 * Real.pi by ring, Real.sqrt_mul (by norm_num)]
    rw [show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hs]
  norm_num

theorem Wigner2BDE.integral_weighted_monomials (a p : ℝ) (ha : 0 < a)
    (j : Finset ℕ) (c : ℕ → ℂ) :
    (∫ y : ℝ, ∑ k ∈ j, c k * Wigner2BDE.monomial a p k y) =
      ∑ k ∈ j, c k * Wigner2BDE.moment a p k := by
  rw [integral_finsetSum j (fun k _ =>
    (Wigner2BDE.integrable_monomial a p ha k).const_mul (c k))]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_const_mul _ _
