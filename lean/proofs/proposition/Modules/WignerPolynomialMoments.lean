import RealGaussianProductMoments
import WignerRatio
import WignerEntropyBound

open MeasureTheory

namespace WignerEntropy

noncomputable section

def vacuumGaussian (z : ℝ × ℝ) : ℝ :=
  Real.exp (-(z.1 ^ 2 + z.2 ^ 2)) / Real.pi

def radius (z : ℝ × ℝ) : ℝ := radial z.1 z.2

def scaledLaguerre (z : ℝ × ℝ) : ℝ := 3 * (laguerreThree (radius z) - 1)

def angular (z : ℝ × ℝ) : ℝ := z.1 ^ 3 - 3 * z.1 * z.2 ^ 2

abbrev Monomial := ℕ × ℕ × ℝ

def expansion : List Monomial → ℝ × ℝ → ℝ
  | [], _ => 0
  | (i, j, c) :: rest, z => c * z.1 ^ i * z.2 ^ j + expansion rest z

def expandedMean : List Monomial → ℝ
  | [] => 0
  | (i, j, c) :: rest =>
    c * (Wigner2BDE.gaussianCoefficient i * Wigner2BDE.gaussianCoefficient j) + expandedMean rest

theorem integrable_expansion (terms : List Monomial) :
    Integrable (fun z => vacuumGaussian z * expansion terms z) volume := by
  induction terms with
  | nil => simp [expansion]
  | cons term rest ih =>
    obtain ⟨i, j, c⟩ := term
    have hm := (Wigner2BDE.integrable_phaseGaussianMonomial i j).const_mul c
    convert hm.add ih using 1
    funext z
    simp only [Wigner2BDE.phaseGaussianMonomial, vacuumGaussian, expansion, Pi.add_apply]
    ring

theorem integral_expansion (terms : List Monomial) :
    (∫ z, vacuumGaussian z * expansion terms z) = expandedMean terms := by
  induction terms with
  | nil => simp [expansion, expandedMean]
  | cons term rest ih =>
    obtain ⟨i, j, c⟩ := term
    have he :
        (fun z => vacuumGaussian z * expansion ((i, j, c) :: rest) z) =
        (fun z => c * Wigner2BDE.phaseGaussianMonomial i j z +
          vacuumGaussian z * expansion rest z) := by
      funext z
      simp only [Wigner2BDE.phaseGaussianMonomial, vacuumGaussian, expansion]
      ring
    rw [he, integral_add ((Wigner2BDE.integrable_phaseGaussianMonomial i j).const_mul c)
      (integrable_expansion rest), integral_const_mul, Wigner2BDE.integral_phaseGaussianMonomial,
      ih, expandedMean]

theorem moment_of_expansion (terms : List Monomial) (p : ℝ × ℝ → ℝ)
    (hp : ∀ z, expansion terms z = p z) (expected : ℝ) (he : expandedMean terms = expected) :
    Integrable (fun z => vacuumGaussian z * p z) volume ∧
      (∫ z, vacuumGaussian z * p z) = expected := by
  have hf : (fun z => vacuumGaussian z * expansion terms z) =
      (fun z => vacuumGaussian z * p z) := funext fun z => by rw [hp z]
  exact ⟨hf ▸ integrable_expansion terms, hf ▸ (integral_expansion terms).trans he⟩

theorem moment_vacuum :
    Integrable vacuumGaussian volume ∧ (∫ z, vacuumGaussian z) = 1 := by
  have h := moment_of_expansion [(0, 0, 1)] (fun _ => 1) (by simp [expansion]) 1 (by
    norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient])
  simpa using h

theorem moment_r :
    Integrable (fun z => vacuumGaussian z * (radius z)) volume ∧
      (∫ z, vacuumGaussian z * (radius z)) = 1 := by
  refine moment_of_expansion
    [(0, 2, 1), (2, 0, 1)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, radius, radial]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_h :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z)) = 0 := by
  refine moment_of_expansion
    [(0, 0, (-6)), (0, 2, 18), (0, 4, (-18)), (0, 6, 4),
      (2, 0, 18), (2, 2, (-36)), (2, 4, 12), (4, 0, (-18)),
      (4, 2, 12), (6, 0, 4)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_rH :
    Integrable (fun z => vacuumGaussian z * (radius z * scaledLaguerre z)) volume ∧
      (∫ z, vacuumGaussian z * (radius z * scaledLaguerre z)) = 18 := by
  refine moment_of_expansion
    [(0, 2, (-6)), (0, 4, 18), (0, 6, (-18)), (0, 8, 4),
      (2, 0, (-6)), (2, 2, 36), (2, 4, (-54)), (2, 6, 16),
      (4, 0, 18), (4, 2, (-54)), (4, 4, 24), (6, 0, (-18)),
      (6, 2, 16), (8, 0, 4)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_h2 :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z ^ 2)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z ^ 2)) = 2196 := by
  refine moment_of_expansion
    [(0, 0, 36), (0, 2, (-216)), (0, 4, 540), (0, 6, (-696)),
      (0, 8, 468), (0, 10, (-144)), (0, 12, 16), (2, 0, (-216)),
      (2, 2, 1080), (2, 4, (-2088)), (2, 6, 1872), (2, 8, (-720)),
      (2, 10, 96), (4, 0, 540), (4, 2, (-2088)), (4, 4, 2808),
      (4, 6, (-1440)), (4, 8, 240), (6, 0, (-696)), (6, 2, 1872),
      (6, 4, (-1440)), (6, 6, 320), (8, 0, 468), (8, 2, (-720)),
      (8, 4, 240), (10, 0, (-144)), (10, 2, 96), (12, 0, 16)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_h3 :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z ^ 3)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z ^ 3)) = 4681584 := by
  refine moment_of_expansion
    [(0, 0, (-216)), (0, 2, 1944), (0, 4, (-7776)), (0, 6, 17928),
      (0, 8, (-25920)), (0, 10, 23976), (0, 12, (-13896)), (0, 14, 4752),
      (0, 16, (-864)), (0, 18, 64), (2, 0, 1944), (2, 2, (-15552)),
      (2, 4, 53784), (2, 6, (-103680)), (2, 8, 119880), (2, 10, (-83376)),
      (2, 12, 33264), (2, 14, (-6912)), (2, 16, 576), (4, 0, (-7776)),
      (4, 2, 53784), (4, 4, (-155520)), (4, 6, 239760), (4, 8, (-208440)),
      (4, 10, 99792), (4, 12, (-24192)), (4, 14, 2304), (6, 0, 17928),
      (6, 2, (-103680)), (6, 4, 239760), (6, 6, (-277920)), (6, 8, 166320),
      (6, 10, (-48384)), (6, 12, 5376), (8, 0, (-25920)), (8, 2, 119880),
      (8, 4, (-208440)), (8, 6, 166320), (8, 8, (-60480)), (8, 10, 8064),
      (10, 0, 23976), (10, 2, (-83376)), (10, 4, 99792), (10, 6, (-48384)),
      (10, 8, 8064), (12, 0, (-13896)), (12, 2, 33264), (12, 4, (-24192)),
      (12, 6, 5376), (14, 0, 4752), (14, 2, (-6912)), (14, 4, 2304),
      (16, 0, (-864)), (16, 2, 576), (18, 0, 64)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_c2 :
    Integrable (fun z => vacuumGaussian z * (angular z ^ 2)) volume ∧
      (∫ z, vacuumGaussian z * (angular z ^ 2)) = 3 := by
  refine moment_of_expansion
    [(2, 4, 9), (4, 2, (-6)), (6, 0, 1)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_hC2 :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z * angular z ^ 2)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z * angular z ^ 2)) = 558 := by
  refine moment_of_expansion
    [(2, 4, (-54)), (2, 6, 162), (2, 8, (-162)), (2, 10, 36),
      (4, 2, 36), (4, 4, 54), (4, 6, (-216)), (4, 8, 84),
      (6, 0, (-6)), (6, 2, (-90)), (6, 4, 36), (6, 6, 40),
      (8, 0, 18), (8, 2, 72), (8, 4, (-24)), (10, 0, (-18)),
      (10, 2, (-12)), (12, 0, 4)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_c :
    Integrable (fun z => vacuumGaussian z * (angular z)) volume ∧
      (∫ z, vacuumGaussian z * (angular z)) = 0 := by
  refine moment_of_expansion
    [(1, 2, (-3)), (3, 0, 1)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_rC :
    Integrable (fun z => vacuumGaussian z * (radius z * angular z)) volume ∧
      (∫ z, vacuumGaussian z * (radius z * angular z)) = 0 := by
  refine moment_of_expansion
    [(1, 4, (-3)), (3, 2, (-2)), (5, 0, 1)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, radius, radial, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_hC :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z * angular z)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z * angular z)) = 0 := by
  refine moment_of_expansion
    [(1, 2, 18), (1, 4, (-54)), (1, 6, 54), (1, 8, (-12)),
      (3, 0, (-6)), (3, 2, (-36)), (3, 4, 90), (3, 6, (-32)),
      (5, 0, 18), (5, 2, 18), (5, 4, (-24)), (7, 0, (-18)),
      (9, 0, 4)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_h2C :
    Integrable (fun z => vacuumGaussian z * (scaledLaguerre z ^ 2 * angular z)) volume ∧
      (∫ z, vacuumGaussian z * (scaledLaguerre z ^ 2 * angular z)) = 0 := by
  refine moment_of_expansion
    [(1, 2, (-108)), (1, 4, 648), (1, 6, (-1620)), (1, 8, 2088),
      (1, 10, (-1404)), (1, 12, 432), (1, 14, (-48)), (3, 0, 36),
      (3, 2, 432), (3, 4, (-2700)), (3, 6, 5568), (3, 8, (-5148)),
      (3, 10, 2016), (3, 12, (-272)), (5, 0, (-216)), (5, 2, (-540)),
      (5, 4, 4176), (5, 6, (-6552)), (5, 8, 3600), (5, 10, (-624)),
      (7, 0, 540), (7, 4, (-2808)), (7, 6, 2880), (7, 8, (-720)),
      (9, 0, (-696)), (9, 2, 468), (9, 4, 720), (9, 6, (-400)),
      (11, 0, 468), (11, 2, (-288)), (11, 4, (-48)), (13, 0, (-144)),
      (13, 2, 48), (15, 0, 16)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, scaledLaguerre, laguerreThree, radius, radial, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

theorem moment_c3 :
    Integrable (fun z => vacuumGaussian z * (angular z ^ 3)) volume ∧
      (∫ z, vacuumGaussian z * (angular z ^ 3)) = 0 := by
  refine moment_of_expansion
    [(3, 6, (-27)), (5, 4, 27), (7, 2, (-9)), (9, 0, 1)]
    _ ?_ _ ?_
  · intro z
    simp only [expansion, angular]
    ring
  · norm_num [expandedMean, Wigner2BDE.gaussianCoefficient, Wigner2BDE.gaussianEvenCoefficient,
      Nat.factorial_succ]

end
end WignerEntropy
