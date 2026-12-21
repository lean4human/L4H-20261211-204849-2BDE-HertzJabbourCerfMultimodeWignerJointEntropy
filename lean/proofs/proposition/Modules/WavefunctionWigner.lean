import GaussianMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory

noncomputable def Wigner2BDE.cubic (x : ℝ) : ℝ := 2*x^3 - 3*x

noncomputable def Wigner2BDE.vacuum (x : ℝ) : ℝ :=
  Real.exp (-x^2/2) / Real.sqrt (Real.sqrt Real.pi)

noncomputable def Wigner2BDE.third (x : ℝ) : ℝ :=
  Wigner2BDE.vacuum x * Wigner2BDE.cubic x / Real.sqrt 3

noncomputable def Wigner2BDE.wave (t x : ℝ) : ℝ :=
  Wigner2BDE.vacuum x * (1 + (t / Real.sqrt 3) * Wigner2BDE.cubic x) /
    Real.sqrt (1+t^2)

theorem Wigner2BDE.wave_superposition (t x : ℝ) :
    Wigner2BDE.wave t x =
      (Wigner2BDE.vacuum x + t * Wigner2BDE.third x) / Real.sqrt (1+t^2) := by
  unfold Wigner2BDE.wave Wigner2BDE.third
  ring

noncomputable def Wigner2BDE.pure (ψ : ℝ → ℝ) (x p : ℝ) : ℝ :=
  (∫ y : ℝ, Complex.exp (-Complex.I * ((p*y : ℝ) : ℂ)) *
      (ψ (x+y/2) : ℂ) * star (ψ (x-y/2) : ℂ)).re / (2*Real.pi)

noncomputable def Wigner2BDE.radius (x p : ℝ) : ℝ := x^2+p^2

noncomputable def Wigner2BDE.radial (x p : ℝ) : ℝ :=
  let r := Wigner2BDE.radius x p;
  -1 + 6*r - 6*r^2 + (4/3)*r^3

noncomputable def Wigner2BDE.angular (x p : ℝ) : ℝ :=
  x^3 - 3*x*p^2

noncomputable def Wigner2BDE.vacuumDensity (x p : ℝ) : ℝ :=
  Real.exp (-Wigner2BDE.radius x p) / Real.pi

noncomputable def Wigner2BDE.polynomialA (v x : ℝ) : ℝ :=
  1 + v * Wigner2BDE.cubic x

noncomputable def Wigner2BDE.polynomialB (v x : ℝ) : ℝ := v * (3*x^2-3/2)

noncomputable def Wigner2BDE.polynomialC (v x : ℝ) : ℝ := v * (3*x/2)

noncomputable def Wigner2BDE.polynomialD (v : ℝ) : ℝ := v/4

theorem Wigner2BDE.displacement_product (v x y : ℝ) :
    (1+v*Wigner2BDE.cubic (x+y/2)) * (1+v*Wigner2BDE.cubic (x-y/2)) =
      let A := Wigner2BDE.polynomialA v x
      let B := Wigner2BDE.polynomialB v x
      let C := Wigner2BDE.polynomialC v x
      let D := Wigner2BDE.polynomialD v
      A^2 + (2*A*C-B^2)*y^2 + (C^2-2*B*D)*y^4 - D^2*y^6 := by
  simp [Wigner2BDE.cubic, Wigner2BDE.polynomialA, Wigner2BDE.polynomialB,
    Wigner2BDE.polynomialC, Wigner2BDE.polynomialD]
  ring

theorem Wigner2BDE.fourier_polynomial (v x p : ℝ) :
    let A := Wigner2BDE.polynomialA v x
    let B := Wigner2BDE.polynomialB v x
    let C := Wigner2BDE.polynomialC v x
    let D := Wigner2BDE.polynomialD v
    A^2 + (2*A*C-B^2)*(2-4*p^2) + (C^2-2*B*D)*(12-48*p^2+16*p^4) -
      D^2*(120-720*p^2+480*p^4-64*p^6) =
    1 + 4*v*Wigner2BDE.angular x p + 3*v^2*Wigner2BDE.radial x p := by
  simp [Wigner2BDE.cubic, Wigner2BDE.polynomialA, Wigner2BDE.polynomialB,
    Wigner2BDE.polynomialC, Wigner2BDE.polynomialD, Wigner2BDE.angular,
    Wigner2BDE.radial, Wigner2BDE.radius]
  ring

theorem Wigner2BDE.integral_four_monomials (a p : ℝ) (ha : 0 < a)
    (c₀ c₂ c₄ c₆ : ℂ) :
    (∫ y : ℝ, c₀ * Wigner2BDE.monomial a p 0 y + c₂ * Wigner2BDE.monomial a p 2 y +
      c₄ * Wigner2BDE.monomial a p 4 y + c₆ * Wigner2BDE.monomial a p 6 y) =
      c₀ * Wigner2BDE.moment a p 0 + c₂ * Wigner2BDE.moment a p 2 +
        c₄ * Wigner2BDE.moment a p 4 + c₆ * Wigner2BDE.moment a p 6 := by
  have h₀ := (Wigner2BDE.integrable_monomial a p ha 0).const_mul c₀
  have h₂ := (Wigner2BDE.integrable_monomial a p ha 2).const_mul c₂
  have h₄ := (Wigner2BDE.integrable_monomial a p ha 4).const_mul c₄
  have h₆ := (Wigner2BDE.integrable_monomial a p ha 6).const_mul c₆
  have h02 := integral_add h₀ h₂
  have h024 := integral_add (h₀.add h₂) h₄
  have h0246 := integral_add ((h₀.add h₂).add h₄) h₆
  simp only [Pi.add_apply] at h024 h0246
  calc
    _ = ((∫ y, c₀ * Wigner2BDE.monomial a p 0 y) +
          (∫ y, c₂ * Wigner2BDE.monomial a p 2 y)) +
          (∫ y, c₄ * Wigner2BDE.monomial a p 4 y) +
          (∫ y, c₆ * Wigner2BDE.monomial a p 6 y) := by
      exact h0246.trans (congrArg (· + _) (h024.trans (congrArg (· + _) h02)))
    _ = _ := by simp only [integral_const_mul, Wigner2BDE.moment]

theorem Wigner2BDE.wave_kernel (t x p y : ℝ) :
    Complex.exp (-Complex.I * ((p*y : ℝ) : ℂ)) *
      (Wigner2BDE.wave t (x+y/2) : ℂ) * star (Wigner2BDE.wave t (x-y/2) : ℂ) =
      (((Real.exp (-x^2)) / (Real.sqrt Real.pi * (1+t^2)) : ℝ) : ℂ) *
      (((1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
        (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2)) : ℝ) : ℂ) *
      Wigner2BDE.kernel (1/4) p y := by
  have he : Real.exp (-(x+y/2)^2/2) * Real.exp (-(x-y/2)^2/2) =
      Real.exp (-x^2) * Real.exp (-(1/4)*y^2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hs : Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi) =
      Real.sqrt Real.pi := Real.mul_self_sqrt (Real.sqrt_nonneg _)
  have ht : Real.sqrt (1+t^2) * Real.sqrt (1+t^2) = 1+t^2 :=
    Real.mul_self_sqrt (by positivity)
  have hk : Complex.exp (-Complex.I * ((p*y : ℝ) : ℂ)) *
      (Real.exp (-(1/4)*y^2) : ℂ) = Wigner2BDE.kernel (1/4) p y := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    unfold Wigner2BDE.kernel
    congr 1
    push_cast
    ring
  have hreal : Wigner2BDE.wave t (x+y/2) * Wigner2BDE.wave t (x-y/2) =
      Real.exp (-(1/4)*y^2) *
        (Real.exp (-x^2) / (Real.sqrt Real.pi*(1+t^2))) *
        ((1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
          (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2))) := by
    simp only [Wigner2BDE.wave, Wigner2BDE.vacuum]
    calc
      _ = (Real.exp (-(x+y/2)^2/2) * Real.exp (-(x-y/2)^2/2)) /
          ((Real.sqrt (Real.sqrt Real.pi) * Real.sqrt (Real.sqrt Real.pi)) *
            (Real.sqrt (1+t^2) * Real.sqrt (1+t^2))) *
          ((1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
            (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2))) := by ring
      _ = _ := by rw [he, hs, ht]; ring
  rw [Complex.star_def, Complex.conj_ofReal, mul_assoc, ← Complex.ofReal_mul, hreal]
  let c := Real.exp (-x^2) / (Real.sqrt Real.pi*(1+t^2))
  let P := (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
    (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2))
  change Complex.exp (-Complex.I * ((p*y : ℝ) : ℂ)) *
    ((Real.exp (-(1/4)*y^2) * c * P : ℝ) : ℂ) =
      (c : ℂ) * (P : ℂ) * Wigner2BDE.kernel (1/4) p y
  rw [Complex.ofReal_mul (Real.exp (-(1/4)*y^2) * c) P,
    Complex.ofReal_mul (Real.exp (-(1/4)*y^2)) c]
  calc
    _ = (c : ℂ) * (P : ℂ) *
        (Complex.exp (-Complex.I * ((p*y : ℝ) : ℂ)) *
          (Real.exp (-(1/4)*y^2) : ℂ)) := by ring
    _ = _ := by rw [hk]

theorem Wigner2BDE.pure_wave_formula (t x p : ℝ) :
    Wigner2BDE.pure (Wigner2BDE.wave t) x p =
      Wigner2BDE.vacuumDensity x p *
        (1 + (4*t/Real.sqrt 3) * Wigner2BDE.angular x p +
          t^2 * Wigner2BDE.radial x p) / (1+t^2) := by
  let v := t / Real.sqrt 3
  let A := Wigner2BDE.polynomialA v x
  let B := Wigner2BDE.polynomialB v x
  let C := Wigner2BDE.polynomialC v x
  let D := Wigner2BDE.polynomialD v
  let scale := Real.exp (-x^2) / (Real.sqrt Real.pi * (1+t^2))
  have he : ∀ y : ℝ,
      (((1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
        (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2)) : ℝ) : ℂ) *
        Wigner2BDE.kernel (1/4) p y =
      (A^2 : ℝ) * Wigner2BDE.monomial (1/4) p 0 y +
        (2*A*C-B^2 : ℝ) * Wigner2BDE.monomial (1/4) p 2 y +
        (C^2-2*B*D : ℝ) * Wigner2BDE.monomial (1/4) p 4 y -
        (D^2 : ℝ) * Wigner2BDE.monomial (1/4) p 6 y := by
    intro y
    rw [show (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
        (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2)) =
          A^2 + (2*A*C-B^2)*y^2 + (C^2-2*B*D)*y^4 - D^2*y^6 from
      Wigner2BDE.displacement_product v x y]
    simp only [Wigner2BDE.monomial, pow_zero, one_mul]
    push_cast
    ring
  have hintegral :
      (∫ y : ℝ,
        (((1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x+y/2)) *
          (1+(t/Real.sqrt 3)*Wigner2BDE.cubic (x-y/2)) : ℝ) : ℂ) *
        Wigner2BDE.kernel (1/4) p y) =
      ((1 + 4*v*Wigner2BDE.angular x p + 3*v^2*Wigner2BDE.radial x p : ℝ) : ℂ) *
        Wigner2BDE.moment (1/4) p 0 := by
    simp_rw [he, sub_eq_add_neg, ← neg_mul]
    rw [Wigner2BDE.integral_four_monomials _ _ (by norm_num)]
    rw [Wigner2BDE.quarterMoments p 2 (by norm_num),
      Wigner2BDE.quarterMoments p 4 (by norm_num),
      Wigner2BDE.quarterMoments p 6 (by norm_num)]
    simp only [Wigner2BDE.quarterCoeff]
    have hpoly := congrArg Complex.ofReal (Wigner2BDE.fourier_polynomial v x p)
    change ((A^2 + (2*A*C-B^2)*(2-4*p^2) +
      (C^2-2*B*D)*(12-48*p^2+16*p^4) -
      D^2*(120-720*p^2+480*p^4-64*p^6) : ℝ) : ℂ) = _ at hpoly
    push_cast at hpoly ⊢
    linear_combination hpoly * Wigner2BDE.moment (1/4) p 0
  have hs : 3 * v^2 = t^2 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hn : Real.sqrt 3 ≠ 0 := by positivity
    simp only [v]
    field_simp
    nlinarith
  have ha : 4*v = 4*t/Real.sqrt 3 := by dsimp [v]; ring
  unfold Wigner2BDE.pure
  simp_rw [Wigner2BDE.wave_kernel, mul_assoc]
  rw [integral_const_mul, hintegral, Wigner2BDE.moment_quarter_zero, hs, ha]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re, Wigner2BDE.vacuumDensity,
    Wigner2BDE.radius]
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsp : Real.sqrt Real.pi ≠ 0 := by positivity
  have ht : 1+t^2 ≠ 0 := by positivity
  have hexp : -x^2 + -p^2 = -(x^2+p^2) := by ring
  calc
    _ = (Real.exp (-x^2) * Real.exp (-p^2)) / Real.pi *
        (1 + (4*t/Real.sqrt 3) * Wigner2BDE.angular x p +
          t^2 * Wigner2BDE.radial x p) / (1+t^2) := by
      field_simp
    _ = _ := by rw [← Real.exp_add, hexp]

theorem Wigner2BDE.mixture_formula (t coherence x p : ℝ) :
    (1+coherence)/2 * Wigner2BDE.pure (Wigner2BDE.wave t) x p +
      (1-coherence)/2 * Wigner2BDE.pure (Wigner2BDE.wave (-t)) x p =
    Wigner2BDE.vacuumDensity x p *
      (1 + t^2 * Wigner2BDE.radial x p +
        (4*coherence*t/Real.sqrt 3) * Wigner2BDE.angular x p) / (1+t^2) := by
  rw [Wigner2BDE.pure_wave_formula, Wigner2BDE.pure_wave_formula, neg_sq]
  ring

theorem Wigner2BDE.selected_mixture (x p : ℝ) :
    (19/20 : ℝ) * Wigner2BDE.pure (Wigner2BDE.wave (1/1000)) x p +
      (1/20 : ℝ) * Wigner2BDE.pure (Wigner2BDE.wave (-(1/1000))) x p =
    Wigner2BDE.vacuumDensity x p *
      (1 + (1/1000 : ℝ)^2 * Wigner2BDE.radial x p +
        (4*(9/10)*(1/1000)/Real.sqrt 3) * Wigner2BDE.angular x p) /
      (1 + (1/1000 : ℝ)^2) := by
  convert Wigner2BDE.mixture_formula (1/1000) (9/10) x p using 1; norm_num

theorem Wigner2BDE.wave_measurable (t : ℝ) :
    Measurable (fun x : ℝ => (Wigner2BDE.wave t x : ℂ)) := by
  unfold Wigner2BDE.wave Wigner2BDE.vacuum Wigner2BDE.cubic
  fun_prop

noncomputable def Wigner2BDE.normCoeff (v : ℝ) (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -6*v
  | 2 => 9*v^2
  | 3 => 4*v
  | 4 => -12*v^2
  | 6 => 4*v^2
  | _ => 0

noncomputable def Wigner2BDE.unitCoeff (k : ℕ) : ℝ :=
  match k with
  | 0 => 1
  | 2 => 1/2
  | 4 => 3/4
  | 6 => 15/8
  | _ => 0

theorem Wigner2BDE.unitMoments (k : ℕ) (hk : k ≤ 6) :
    Wigner2BDE.moment 1 0 k =
      ((Wigner2BDE.unitCoeff k * Real.sqrt Real.pi : ℝ) : ℂ) := by
  have h0 := Wigner2BDE.moment_zero 1 0 (by norm_num)
  have step := Wigner2BDE.moment_step 1 0 (by norm_num)
  have h1 := step 0
  have h2 := step 1
  have h3 := step 2
  have h4 := step 3
  have h5 := step 4
  have h6 := step 5
  norm_num at h0 h1 h2 h3 h4 h5 h6
  interval_cases k <;>
    simp only [h0, h1, h2, h3, h4, h5, h6, Wigner2BDE.unitCoeff] <;>
    push_cast <;> ring

theorem Wigner2BDE.wave_norm_polynomial (t x : ℝ) :
    Wigner2BDE.wave t x ^ 2 =
      (Real.sqrt Real.pi * (1+t^2))⁻¹ *
        (∑ k ∈ Finset.range 7, Wigner2BDE.normCoeff (t / Real.sqrt 3) k * x^k) *
        Real.exp (-x^2) := by
  have hs : Real.sqrt (Real.sqrt Real.pi)^2 = Real.sqrt Real.pi :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht : Real.sqrt (1+t^2)^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have he : Real.exp (-x^2/2)^2 = Real.exp (-x^2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold Wigner2BDE.wave Wigner2BDE.vacuum
  rw [div_pow, mul_pow, div_pow, hs, ht, he]
  norm_num [Finset.sum_range_succ, Wigner2BDE.normCoeff, Wigner2BDE.cubic]; ring

theorem Wigner2BDE.wave_norm_integral (t : ℝ) :
    (∫ x : ℝ, ‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ)) = 1 := by
  let v := t / Real.sqrt 3
  let c := (Real.sqrt Real.pi * (1+t^2))⁻¹
  have hb (x : ℝ) : ‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ) =
      Wigner2BDE.wave t x^2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hm (x : ℝ) (k : ℕ) :
      Wigner2BDE.monomial 1 0 k x = ((x^k * Real.exp (-x^2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]
    unfold Wigner2BDE.monomial Wigner2BDE.kernel
    push_cast
    simp
  have hpoint (x : ℝ) : Complex.ofReal (‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ)) =
      (c : ℂ) * ∑ k ∈ Finset.range 7,
        (Wigner2BDE.normCoeff v k : ℂ) * Wigner2BDE.monomial 1 0 k x := by
    rw [hb x, Wigner2BDE.wave_norm_polynomial]
    simp only [hm]
    push_cast
    rw [mul_assoc]
    rw [Finset.sum_mul]
    congr 1
    · simp only [c, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_pow]
    · apply Finset.sum_congr rfl
      intro k _
      ring
  have hC : (∫ x : ℝ, Complex.ofReal (‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ))) = 1 := by
    simp_rw [hpoint]
    rw [integral_const_mul, Wigner2BDE.integral_weighted_monomials _ _ (by norm_num)]
    have hs (k : ℕ) (hk : k ∈ Finset.range 7) :=
      Wigner2BDE.unitMoments k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    have hrewrite :
        (∑ k ∈ Finset.range 7,
          (Wigner2BDE.normCoeff v k : ℂ) * Wigner2BDE.moment 1 0 k) =
        (∑ k ∈ Finset.range 7, (Wigner2BDE.normCoeff v k : ℂ) *
          ((Wigner2BDE.unitCoeff k * Real.sqrt Real.pi : ℝ) : ℂ)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hs k hk]
    rw [hrewrite]
    have hv : 3*v^2 = t^2 := by
      have h₁ := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have h₂ : Real.sqrt 3 ≠ 0 := by positivity
      dsimp [v]
      field_simp
      nlinarith
    have hnorm :
        (∑ k ∈ Finset.range 7, Wigner2BDE.normCoeff v k *
          (Wigner2BDE.unitCoeff k * Real.sqrt Real.pi)) =
          Real.sqrt Real.pi * (1+t^2) := by
      norm_num [Finset.sum_range_succ, Wigner2BDE.normCoeff, Wigner2BDE.unitCoeff]
      linear_combination (Real.sqrt Real.pi) * hv
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, hnorm]
    rw [show c * (Real.sqrt Real.pi * (1+t^2)) = 1 by
      dsimp [c]
      exact inv_mul_cancel₀ (by positivity)]
    norm_num
  rw [integral_complex_ofReal] at hC
  exact_mod_cast hC

theorem Wigner2BDE.wave_normalized (t : ℝ) :
    Integrable (fun x : ℝ => ‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ)) ∧
      (∫ x : ℝ, ‖(Wigner2BDE.wave t x : ℂ)‖ ^ (2 : ℕ)) = 1 :=
  ⟨integrable_of_integral_eq_one (Wigner2BDE.wave_norm_integral t),
    Wigner2BDE.wave_norm_integral t⟩
