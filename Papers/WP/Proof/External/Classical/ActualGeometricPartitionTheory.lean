import Papers.WP.Proof.External.Classical.ActualPartitionDVV
import Papers.WP.Proof.Intersection.KdV.GenusKdV.NumericalTheory

/-! Comparison against the constructed Lenard solution, with no numerical theory parameter. -/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing
open WP.Analysis.DifferentialPolynomials

variable (D : ∀ g n, DMClasses.{u} g n)
    (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hsym : ∀ (g : ℕ) (d e : List ℤ), d.Perm e → geometricPsi D g d = geometricPsi D g e)
    (hstr : ∀ (g : ℕ) (d : List ℤ), Stable g d.length →
      geometricPsi D g (0 :: d) =
        ∑ j ∈ Finset.range d.length, geometricPsi D g (d.set j (d[j]! - 1)))
    (hdil : ∀ (g : ℕ) (d : List ℤ), Stable g d.length →
      geometricPsi D g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi D g d)
    (hmain : GeometricPartitionDVV D)

include h₀ h₁ hsym hstr hdil hmain in
/-- All signed pairings agree with the coefficients of the normalized tau potential. -/
theorem geometricPsi_eq_tauPsi : geometricPsi D = tauPsi :=
  geometricPsi_eq_of_partitionDVV D topologicalPsiTheory h₀ h₁ hsym hstr hdil hmain

include h₀ h₁ hsym hstr hdil hmain in
/-- Every pivot law follows from the sorted equations and the forgetful laws. -/
theorem geometricPsi_all_pivots (g pivot : ℕ) (d : List ℤ) (hd : ∀ k ∈ d, 0 ≤ k)
    (hc : 2 ≤ complexity g (d.length + 1)) :
    weighted (geometricPsi D) g ((pivot : ℤ) :: d) = dvvRHS (geometricPsi D) g pivot d := by
  rw [geometricPsi_eq_tauPsi D h₀ h₁ hsym hstr hdil hmain]
  exact topologicalPsiTheory.dvv g pivot d hd hc

/-- The signed entries are exactly the integrals of the supplied geometric classes.
Existence of the classes and the restricted geometric relations remain hypotheses. -/
def geometricTheoryOfPartitions : PsiTheory where
  psi := geometricPsi D
  vanish := geometricPsi_vanish_of_pairing D
  symmetry := hsym
  base₀ := h₀
  base₁ := h₁
  string := hstr
  dilaton := hdil
  dvv := geometricPsi_all_pivots D h₀ h₁ hsym hstr hdil hmain

/-- The same classes give the pure and mixed identifications for the geometric theory. -/
def geometricRealizationOfPartitions (hproj : KappaProjection D) :
    IntersectionRealization.{u} (geometricTheoryOfPartitions D h₀ h₁ hsym hstr hdil hmain) :=
  intersectionRealizationOfTopDVV D _ h₀ h₁
    (geometricTopDVV_of_partitionDVV D topologicalPsiTheory h₀ h₁ hsym hstr hdil hmain) hproj

/-- Pairing the same classes against the independently constructed hierarchy
has exactly the same mixed transformation. -/
def tauRealizationOfPartitions (hproj : KappaProjection D) :
    IntersectionRealization.{u} topologicalPsiTheory :=
  intersectionRealizationOfTopDVV D topologicalPsiTheory h₀ h₁
    (geometricTopDVV_of_partitionDVV D topologicalPsiTheory h₀ h₁ hsym hstr hdil hmain) hproj

theorem partitionRealizations_same_classes (hproj : KappaProjection D) :
    (geometricRealizationOfPartitions D h₀ h₁ hsym hstr hdil hmain hproj).classes =
      (tauRealizationOfPartitions D h₀ h₁ hsym hstr hdil hmain hproj).classes := rfl

end WP.External.TopPairing
