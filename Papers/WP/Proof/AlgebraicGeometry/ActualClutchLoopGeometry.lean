import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopNodal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableScalarGenericPrestable

/-! Dimension, constants and native cohomology finiteness of the pinched curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)

local notation "D" => (P.f.equalizer P.l)
local notation "p" => Spec.algebraMap D P.ring
local notation "z" => actualPinchOriginResidue P.f P.l

open WP.Geometry WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData

theorem dimension [IsAlgClosed K] [IsProper q] (h : AtWorstNodal q) :
    topologicalKrullDim P.Y = 1 := by
  let _ := P.proper
  let _ : IsLocallyNoetherian P.Y := LocallyOfFiniteType.isLocallyNoetherian P.d
  let _ : CompactSpace ↥P.Y := QuasiCompact.compactSpace_of_compactSpace P.d
  let _ : IsNoetherian P.Y := ⟨⟩
  let _ : IsReduced P.Y := atWorstNodal_isReduced _ (P.nodal h)
  let A : IrreducibleComponent P.Y :=
    ⟨irreducibleComponent P.origin,irreducibleComponent_mem_irreducibleComponents _⟩
  let i := actualReducedCurveComponentι A
  have hi : Set.range i = A.val := by
    unfold i
    rw [actualReducedCurveComponentι,range_subschemeι]
    rfl
  let _ : IsReduced (actualReducedCurveComponent A) :=
    vanishingIdeal_subscheme_isReduced ⟨A.val,isClosed_of_mem_irreducibleComponents _ A.property⟩
  have hd := actualNodal_closedComponent_dimension_eq_one P.d (P.nodal h) i
    (hi.symm ▸ A.property)
  exact (actualNodalCurve_dimensionLeOne P.d (P.nodal h)).antisymm
    (hd.symm.le.trans i.isClosedEmbedding.isInducing.topologicalKrullDim_le)

abbrev genus := Module.finrank K (nativeStructureCohomology P.d 1)

theorem prestable [IsAlgClosed K] (h : PrestableFieldFibre q g) (ha : a ≫ q = 𝟙 _) :
    PrestableFieldFibre P.d P.genus := by
  let _ := h.proper
  let _ := P.proper
  let _ := P.connected h
  let _ : IsReduced P.Y := atWorstNodal_isReduced _ (P.nodal h.nodal)
  exact ⟨inferInstance,P.dimension h.nodal,actualProperReducedConnected_constants P.d
    (a ≫ P.m) (by rw [Category.assoc,P.over_base,ha]),
    actualProperNodalCurve_nativeH1_finite P.d (P.nodal h.nodal),rfl,P.nodal h.nodal⟩

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
