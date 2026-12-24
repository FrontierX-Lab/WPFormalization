import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineFibreTensor
import Papers.WP.Proof.AlgebraicGeometry.ActualMonogenicProjectionPrincipalOpen
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveLineLaurentSectionSplitting
import Mathlib.RingTheory.PrincipalIdealDomain

/-! The original finite flat nodal projection has monic presentations on
principal neighbourhoods of the actual closed points of the line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct TopologicalSpace
open WP.Geometry.GroundSections WP.Geometry.Prestable
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.AlgebraicGeometry.ProjectiveH1
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}}

/-- An actual monic algebra presentation on the true principal open of
an original affine projective-line chart, at its given point. -/
def ActualProjectionMonicPrincipalAt (E : X ⟶ projectiveLine K) (i : Bool)
    (y : projectiveLine K) (hy : y ∈ (linePolynomialChart K i).opensRange) : Prop :=
  let U := (linePolynomialChart K i).opensRange
  let R := Γ(projectiveLine K, U)
  let B := Γ(X, E ⁻¹ᵁ U)
  letI : Algebra R B := (E.app U).hom.toAlgebra
  ∃ r : R, actualAffineFibreResidueMap U y hy r ≠ 0 ∧
    ∃ (p : (Localization.Away r)[X]) (_ : p.Monic),
      Nonempty (AdjoinRoot p ≃ₐ[Localization.Away r] (Localization.Away r ⊗[R] B))

set_option maxHeartbeats 1600000 in
-- The actual finite-flat chart sections are finite free over the original polynomial chart.
/-- A monogenic closed fibre algebra of the original finite flat
projective-line map gives an actual monic presentation near that point. -/
theorem actualProjectionMonicPrincipalAt_of_fibre (E : X ⟶ projectiveLine K) [IsFinite E] [Flat E]
    (i : Bool) (y : projectiveLine K) (hy : y ∈ (linePolynomialChart K i).opensRange)
    (hyClosed : IsClosed ({y} : Set (projectiveLine K)))
    (hBasis : let k := (projectiveLine K).residueField y
      letI : Algebra k Γ(E.fiber y, ⊤) := groundAlgebra (K := k) (E.fiberToSpecResidueField y)
      Nonempty (PowerBasis k Γ(E.fiber y, ⊤))) : ActualProjectionMonicPrincipalAt E i y hy := by
  let γ := linePolynomialChart K i
  let U := γ.opensRange
  let V := E ⁻¹ᵁ U
  let R := Γ(projectiveLine K, U)
  let B := Γ(X, V)
  let k := (projectiveLine K).residueField y
  have hU : IsAffineOpen U := isAffineOpen_opensRange γ
  have hV : IsAffineOpen V := hU.preimage E
  let : Algebra R B := (E.app U).hom.toAlgebra
  let : Algebra R k := (actualAffineFibreResidueMap U y hy).hom.toAlgebra
  let : Algebra k Γ(E.fiber y, ⊤) := groundAlgebra (K := k) (E.fiberToSpecResidueField y)
  let e := (affineImageSectionsIso γ).commRingCatIsoToRingEquiv
  let : IsDomain R := e.isDomain_iff.mpr inferInstance
  let : IsPrincipalIdealRing R := IsPrincipalIdealRing.of_surjective e.symm e.symm.surjective
  let : Module.Finite R B := E.finite_app U hU
  let : Module.Flat R B := by
    have h := E.flat_appLE hU hV le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at h
  let B₀ := Module.finBasis R B
  obtain ⟨b⟩ := hBasis
  let eF := actualFiniteAffineFibreTensorEquiv E U hU y hy
  let c := b.map eF.symm
  have hRes : Function.Surjective (algebraMap R k) :=
    actualAffineFibreResidueMap_surjective U hU y hy hyClosed
  obtain ⟨r, x, hr, hx, p, hp, eP, hDegree, hRoot⟩ :=
    actualMonogenicPresentation_exists_on_principalOpen hRes B₀ c
  exact ⟨r, hr, p, hp, ⟨eP⟩⟩

/-- The actual finite flat nodal projection is monogenic on principal
neighbourhoods of all original closed points of either original chart. -/
theorem exists_actualNodalFiniteFlatProjection_monogenicPrincipalOpens
    [IsAlgClosed K] [CharZero K] [IsReduced X] {genus : ℕ}
    (q : X ⟶ Spec (CommRingCat.of K)) (F : PrestableFieldFibre q genus) :
    ∃ E : X ⟶ projectiveLine K, E ≫ lineStructureMorphism K = q ∧ IsFinite E ∧ Flat E ∧
      ∀ (i : Bool) (y : projectiveLine K) (hy : y ∈ (linePolynomialChart K i).opensRange),
        IsClosed ({y} : Set (projectiveLine K)) → ActualProjectionMonicPrincipalAt E i y hy := by
  obtain ⟨E, hE, hFin, hFlat, h⟩ := exists_actualNodalFiniteFlatProjection_monogenicClosedFibres q F
  let : IsFinite E := hFin
  let : Flat E := hFlat
  exact ⟨E, hE, hFin, hFlat, fun i y hy hyClosed =>
    actualProjectionMonicPrincipalAt_of_fibre E i y hy hyClosed (h y hyClosed)⟩

end WP.AlgebraicGeometry.MarkedCurves
