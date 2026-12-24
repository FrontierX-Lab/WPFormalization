import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBasisPair

/-! An ordered peripheral free basis in the three-ended reference surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable


open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}


namespace Trinion

open FreeGroup (of)

open WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.Spectral.Classical

def model : Fixed := ⟨0,3,by decide,fun _ => 0,fun _ => le_rfl⟩

theorem inverse_right {G : SurfaceGroup} {x y : Deck G}
    (h : pslConjugateOrInverse x y) : pslConjugateOrInverse x y⁻¹ := by
  obtain ⟨d,hd|hd⟩ := h
  · exact ⟨d,Or.inr (by rw [hd]; group)⟩
  exact ⟨d,Or.inl (by rw [hd]; group)⟩

structure Frame where
  B : FreeGroup Bool ≃* Deck model.Source.val
  x : Fin 3
  y : Fin 3
  z : Fin 3
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  first : pslConjugateOrInverse (model.P.generator x) (B (of true))
  second : pslConjugateOrInverse (model.P.generator y) (B (of false))
  third : pslConjugateOrInverse (model.P.generator z) (B (of false * of true))

theorem frame : Nonempty Frame := by
  obtain ⟨E,i,j,hij,hi,hj⟩ := reference_labelled_meridians model.Source model.P
    (actualWPPants 0 3 model.hs)
  obtain ⟨x,hx,k,hik,hjk,hk⟩ := reference_original_product_from_labelled_meridians
    model.Source model.P E i j hi hj
  obtain ⟨B,ha,hb⟩ := meridian_basis (R := model.Source) E hx
  refine ⟨⟨B,j,i,k,hij.symm,hjk,hik,?_,?_,?_⟩⟩
  · rw [ha]
    rcases hx with rfl|rfl
    · exact hj
    exact inverse_right hj
  · rw [hb]
    exact hi
  rw [map_mul,hb,ha]
  simpa only [inv_inv] using inverse_right (G := model.Source.val)
    (x := model.P.generator k) (y := (E pantsInteriorLeftMeridian * x)⁻¹) hk

end Trinion
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
