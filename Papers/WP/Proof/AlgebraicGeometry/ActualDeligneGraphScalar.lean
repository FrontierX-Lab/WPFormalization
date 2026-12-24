import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGraphAdjunction

/-! The canonical affine inverse image preserves differentials for arbitrary sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph

open WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.ActualRelativeAffineCanonicalLine
open TensorProduct KaehlerDifferential Opposite
open scoped TensorProduct

open Adjunction

open WP.Geometry.ModuleHomSheaf

variable {g n : ℕ}

open WP.Geometry.SectionConormal.Comparison Sections
variable {R : Type} [CommRing R]
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

local notation "dualLine" => actualStableCanonicalModuleLine_arbitraryBase
local notation "omegaBase" => actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase

section Scalar

variable (S : Type) [CommRing S] [Algebra R S]

local notation "f" => Spec.map (CommRingCat.ofHom (algebraMap R S))

private def scalarAtlas :
    (Scheme.Modules.pullback (pullback.fst F.prestable.projection f)).obj (dualLine F) ≅
      dualLine (cartesianStableFamily F f) := by
  let := separated F
  exact actualCanonicalModuleAtlasLine_baseChangeIso (S := S)
    (atlas F) (atlas (cartesianStableFamily F f))

private theorem scalarAtlas_eq : omegaBase F f = scalarAtlas F S := by
  have hA : actualAffineMapAlgebra f = ‹Algebra R S› := by
    unfold actualAffineMapAlgebra
    rw [Spec.preimage_map]
    exact toAlgebra_algebraMap
  have h (A B : Algebra R S) (he : A = B) :
      HEq (letI := A; scalarAtlas F S) (letI := B; scalarAtlas F S) := by
    cases he
    rfl
  unfold actualStableCanonicalModuleLine_baseChangeIso_arbitraryBase
  rw [eq_mpr_eq_cast]
  exact eq_of_heq ((cast_heq _ _).trans (h _ _ hA))

end Scalar


set_option maxHeartbeats 1500000 in
-- Identify the canonical inverse image after a general affine change of scalars.
theorem base_preserves {S : Type} [CommRing S]
    (t : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of R)) :
    letI := separated F
    letI := separated (cartesianStableFamily F t)
    Preserves (atlas F) (atlas (cartesianStableFamily F t))
      (pullback.fst F.prestable.projection t) (omegaBase F t).hom := by
  let _ := actualAffineMapAlgebra t
  rw [← actualAffineMapAlgebra_SpecMap t]
  let _ := separated F
  let _ := separated (cartesianStableFamily F (Spec.algebraMap R S))
  rw [scalarAtlas_eq F S]
  intro y U V hU hp hV i j k a
  exact actualValuationAtlasDerivative_baseChange (S := S) (atlas F)
    (atlas (cartesianStableFamily F (Spec.algebraMap R S))) hU hp hV i j k a

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Graph
