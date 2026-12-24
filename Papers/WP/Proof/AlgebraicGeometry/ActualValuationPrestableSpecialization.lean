import Papers.WP.Proof.AlgebraicGeometry.ActualValuationPencilGenus
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRetainedSections
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelImageDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericPrestable

/-! Connectedness and genus of all field fibres from a single free affine cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Opposite TopologicalSpace TensorProduct Polynomial
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

local notation:max "pt " R:max => Spec (CommRingCat.of R)

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
  {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
  {g : ℕ} {X N : Scheme.{0}} {p : X ⟶ pt K}
  (π : N ⟶ pt V) [Flat π] [IsProper π] {i : X ⟶ N}


theorem specialize (D : PrestableFieldFibre p g)
    (hi : IsPullback i p π (Spec.algebraMap V K)) (hn : HasActualNodalFieldFibres π)
    (U : Bool → N.Opens) (hU : iSup U = ⊤)
    (ha : ∀ i, IsAffineOpen (U i)) (hw : IsAffineOpen (U false ⊓ U true))
    [Module.Free V (HOne π U)] [Module.Finite V (HOne π U)] :
    ∀ (L : Type) [Field L] (w : pt L ⟶ pt V),
      Nonempty (PrestableFieldFibre (pullback.snd π w) g) := by
  let _ : IsProper p := D.proper
  let _ : JacobsonSpace ↥X := LocallyOfFiniteType.jacobsonSpace p
  let _ := actualPrestableFieldFibre_nonempty D
  obtain ⟨x,_,hx⟩ := nonempty_inter_closedPoints (Z := Set.univ (α := X))
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  let t := pointOfClosedPoint p x hx
  have ht : (t ≫ i) ≫ π = Spec.algebraMap V K := by
    rw [Category.assoc,hi.w,← Category.assoc,show t ≫ p = 𝟙 _ from
      pointOfClosedPoint_comp p x hx,Category.id_comp]
  obtain ⟨m,⟨hm,_⟩,_⟩ := StableReal.proper_section π (t ≫ i) ht
  have hc := actualFlatMarkedFamily_constants_bijective_of_scalar hi
    (IsFractionRing.injective V K) m hm D.constants.surjective
  have hg : Module.finrank V (HOne π U) = g := (genus hi U hU ha hw).symm.trans D.genus
  intro L _ w
  obtain ⟨φ,rfl⟩ := Spec.map_surjective w
  let : Algebra V L := φ.hom.toAlgebra
  let u := Spec.algebraMap V L
  obtain ⟨hConn,hConst⟩ := actualFlatMarkedTwoOpenFieldFibre_connected
    (IsPullback.of_hasPullback π u) m hm U hU ha hw hc
  exact ⟨{
    proper := inferInstanceAs (IsProper (pullback.snd π u))
    dimension := actualProperNodalFieldFibre_dimension_eq_one π hn u
    constants := hConst
    finiteH1 := actualProperNodalCurve_nativeH1_finite _ (hn L u)
    genus := (genus (IsPullback.of_hasPullback π u) U hU ha hw).trans hg
    nodal := hn L u }⟩
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
