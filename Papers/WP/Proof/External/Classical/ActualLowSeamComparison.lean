import Papers.WP.Proof.External.Classical.ActualLowAreaFiberComparison
import Papers.WP.Proof.External.Classical.ActualSeamOrbitMass
import Papers.WP.Proof.Intersection.Uniqueness

/-! Identify low shifted masses from a quotient atlas and pointwise gap
identities. The same class family also serves every numerical theory. -/

noncomputable section
set_option autoImplicit false
namespace WP.External.TopPairing
open WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials MeasureTheory Set
open scoped ENNReal

variable {Q : Type} [MeasurableSpace Q]

/-- A marked cover and the two-sheeted stabilizer of the torus seam.
The equality is a pointwise partition on the marked space. -/
def OneHoledSeams (ν : Measure Q) (L : ℝ) : Prop :=
  ∃ (K X : Type) (_ : Group K) (_ : Countable K) (_ : MulAction K X)
    (_ : MeasurableSpace X) (μ : Measure X) (_ : SeamQuotient K μ ν)
    (H : Subgroup K) (C : SeamChart μ H 2), ∀ x : X,
    (∑' c : K ⧸ H, ENNReal.ofReal
      (fourMarkedNormalizedGap L 0 (2 * (C.coord (c.out⁻¹ • x)).1))) = 1

/-- Three seam orbits on a common marked cover of the four-marked quotient. -/
def FourMarkedSeams (ν : Measure Q) (L : Fin 4 → ℝ) : Prop :=
  ∃ (K X : Type) (_ : Group K) (_ : Countable K) (_ : MulAction K X)
    (_ : MeasurableSpace X) (μ : Measure X) (_ : SeamQuotient K μ ν)
    (H : Fin 3 → Subgroup K) (C : ∀ i, SeamChart μ (H i) 1), ∀ x : X,
    (∑ i : Fin 3, ∑' c : K ⧸ H i, ENNReal.ofReal
      (fourMarkedNormalizedGap (L 0) (L i.succ) ((C i).coord (c.out⁻¹ • x)).1)) = 1

variable (D : ∀ g n, DMClasses.{0} g n)

/-- The partition equations determine an intersection realization for every
input of the original numerical interface, preserving the given class family. -/
theorem realization_of_area_partitions (h : LowAreaFibers D)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1)))
    (hdvv : GeometricPartitionDVV D) (P : PsiTheory) :
    ∃ I : IntersectionRealization.{0} P, I.classes = D := by
  rw [PsiTheory.eq_of_unique P topologicalPsiTheory]
  exact (partitionCriterion_of_area_fibers D h hr hf).mp hdvv

/-- The orbit partitions replace both mass hypotheses in complex dimension
one. No total WP volume formula for either type occurs among the inputs. -/
theorem low_shifted_mass_of_seams (h : LowAreaFibers D)
    {M : ∀ _g n : ℕ, (Fin n → ℝ) → Type} [∀ g n L, MeasurableSpace (M g n L)]
    (μ : ∀ g n L, Measure (M g n L))
    (ht : ∀ L : Fin 3 → ℝ, (∀ i, 0 ≤ L i) → μ 0 3 L univ = 1)
    (h4 : ∀ L : Fin 4 → ℝ, (∀ i, 0 ≤ L i) → FourMarkedSeams (μ 0 4 L) L)
    (h1 : ∀ L : Fin 1 → ℝ, (∀ i, 0 ≤ L i) → OneHoledSeams (μ 1 1 L) (L 0))
    (g n : ℕ) (L : Fin n → ℝ) (hs : Stable g n) (hL : ∀ i, 0 ≤ L i)
    (hd : dimension g n ≤ 1) :
    let C := D g n
    (μ g n L univ).toReal = C.integral ((C.wpClass + ∑ i, (L i ^ 2 / 2) • C.psi i) ^
      dimension g n) / (dimension g n).factorial := by
  refine low_shifted_mass_of_unfolding D h (fun g n l => μ g n l univ) ht ?_ ?_ g n L hs hL hd
  · intro l hl
    obtain ⟨K, X, _, _, _, _, η, A, H, C, gap⟩ := h4 l hl
    exact fourMarked_mass_of_seam_orbits A H C l gap
  · intro l hl
    obtain ⟨K, X, _, _, _, _, η, A, H, C, gap⟩ := h1 l hl
    exact oneHoled_mass_of_seam_orbit A C (l 0) gap

end WP.External.TopPairing
