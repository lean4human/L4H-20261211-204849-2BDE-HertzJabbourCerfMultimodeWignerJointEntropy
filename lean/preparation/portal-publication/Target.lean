import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (hbar : ℝ), 0 < hbar →
    let Configuration := Fin n → ℝ
    ∀ (weights : ℕ → ℝ) (wavefunctions : ℕ → Configuration → ℂ),
      Summable weights →
      (∀ j, 0 ≤ weights j) →
      tsum weights = 1 →
      (∀ j, Measurable (wavefunctions j)) →
      (∀ j,
        let normSq := fun x : Configuration => ‖wavefunctions j x‖ ^ (2 : ℕ)
        MeasureTheory.Integrable normSq MeasureTheory.volume ∧
          MeasureTheory.integral MeasureTheory.volume normSq = 1) →
      let pureWigner := fun (psi : Configuration → ℂ) (x p : Configuration) =>
        let integrand := fun y : Configuration =>
          let pairing := Finset.sum Finset.univ (fun i : Fin n => p i * y i)
          Complex.exp (-Complex.I * Complex.ofReal (pairing / hbar)) *
            psi (fun i => x i + y i / 2) * star (psi (fun i => x i - y i / 2))
        Complex.re (MeasureTheory.integral MeasureTheory.volume integrand) /
          (2 * Real.pi * hbar) ^ n
      let wigner := fun r : Configuration × Configuration =>
        tsum (fun j : ℕ => weights j * pureWigner (wavefunctions j) r.1 r.2)
      (∀ r, 0 ≤ wigner r) →
      let upperBound : ℝ := ((Real.pi * hbar) ^ n)⁻¹
      (n : ENNReal) ≤ MeasureTheory.lintegral MeasureTheory.volume
        (fun r => ENNReal.ofReal (wigner r * Real.log (upperBound / wigner r)))
