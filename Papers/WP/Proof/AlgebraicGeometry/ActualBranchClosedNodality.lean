import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralSmoothSource
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDiscGenericLine
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchDiscGenericNode

/-! The special fibre of the finite cover is nodal at every point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open IsLocalRing


open WP.AlgebraicGeometry.UniversalSmoothing
  WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion
open TopologicalSpace
local notation:max "pt " R:max => Spec (CommRingCat.of R)

open BranchTrace NodeLaurent Polynomial WP.Geometry.NodeAlgebra

open StableBranchCover WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents

variable {V K : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
  [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
local notation "k" => ResidueField V
local notation "ι" => Spec.map (CommRingCat.ofHom (residue V))


set_option maxHeartbeats 1900000 in
-- Compare the relative polynomial scalar towers and the branches on the same finite cover.
theorem closed_test {g : ℕ} (F : StableMarkedCurveFamily (pt K) g 0)
    (hs : Smooth F.prestable.projection) : ClosedTest V F := by
  let _ : IsAlgClosed (k) := closed_image K (residue V) residue_surjective
  let _ : CharZero (k) := charZero_of_injective_ringHom
    ((residue V).comp (algebraMap ℂ V)).injective
  obtain ⟨hI,hsm,hDim⟩ := smooth_source F (Spec.algebraMap V K ≫ Spec.algebraMap ℂ V) hs
  intro J T f u N i j _ _ _ het hf hY _ hc hb he hX _ hN hj hs' hg hflat hpr hl hgr _
  let p := T.prestable.projection
  let _ := F.prestable.proper
  apply atWorstNodal_of_closed
  intro y hy
  let z := induced j p ι y
  let _ : IsFinite (induced j p ι) := MorphismProperty.of_isPullback
    (induced_pullback j p ι) hj
  have hz : IsClosed ({z} : Set ↥(pullback p ι)) := by
    rw [show ({z} : Set ↥(pullback p ι)) = induced j p ι '' {y} from
      Set.image_singleton.symm]
    exact (induced j p ι).isClosedMap _ hy
  rcases target_disc T hc z hz with ⟨D,h⟩ | ⟨d,D,hd,hm,h,_,_⟩
  · obtain ⟨B,_,_,_,_,w,ho,hw,hwbase,_,_,_,_,_,_⟩ := line_source D j hg
    exact line_test T.prestable j y hy D w hw hwbase
      (D.line_generic J hY hX he hf het T.prestable.marks hb hw hwbase hsm hDim h)
  let _ : IsDomain (NodeRing V d) := node_domain d hd
  let a : Algebra V[X] (NodeRing V d) := (quadraticCoordinate d).toRingHom.toAlgebra
  let _ := a.toSMul
  obtain ⟨_,B,_,_,_,_,_,_,w,ho,hw,hwbase,_,_,_,_,hAB,_,_,_,_,_,_,_⟩ :=
    node_source D j hg (quadratic_finite d) (node_projection_injective d hd)
  have hx : algebraMap (NodeRing V d) B (nodeX d + nodeY d) =
      algebraMap V[X] B Polynomial.X := by
    rw [IsScalarTower.algebraMap_apply V[X] (NodeRing V d) B]
    exact congrArg (algebraMap (NodeRing V d) B) (aeval_X _).symm
  exact node_test T.prestable j y hy hg hm D hx w hw hwbase
    (D.node_generic J hY hX he hf het T.prestable.marks hb hw h)
end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
