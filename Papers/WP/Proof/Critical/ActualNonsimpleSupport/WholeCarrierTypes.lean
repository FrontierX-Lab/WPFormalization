import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrierSlots
import Papers.WP.Proof.Geometry.ActualCorePI1.Coordinates
import Papers.WP.Proof.Topology.ActualFiniteCutSameImageCusps

/-! The actual orbit record reads the genus, cusps and positive slot count
of the normalized carrier in the original Huang type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.NonsimpleArea
open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortSingleCurveMinimalityGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.PrimitiveNetwork
open WP.V5.Stage1.PhysicalPairCut WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport
open WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.Critical.ShortConfiguration

/-- The selected native star record has precisely the topological type of
the original normalized singleton support, including inherited cusp ends. -/
theorem original_nonsimple_carrier_type_eq_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (hcA : CompleteAmbient A)
    {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (β : Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
    (hst : Stable g n) (γ : (A.model g n X).curves.Primitive)
    (hγ : ¬ SimpleTrace (A.model g n X) γ) :
    let B := A.model g n X
    let l := chosenAmbientWPLift W₀ g n X
    ∃ (support : SupportingPieceData B {γ}) (q : StarRecord B (hcA g n X) l β),
      let Y := support.piece
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      Y.point '' intrinsicInterior Y.model = Q.point '' intrinsicInterior Q.model ∧
      Y.model.genus = Q.model.genus ∧ Y.model.cusps = Q.model.cusps ∧
      Y.model.boundaries = Q.model.boundaries ∧
      (∃ e : Fin Y.model.boundaries ≃ Fin Q.model.boundaries, ∀ j,
        Y.primitiveProjection (Y.boundary.curve j) = Q.primitiveProjection (Q.boundary.curve (e j))) ∧
      boundaryLength Q.boundary ≤ 2 * B.curves.length γ := by
  intro B l
  let hc := hcA g n X
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let Y₀ := actualNonsimpleSupport B hc l γ hγ
  let Y := Y₀.piece
  obtain ⟨q, hQMin, _⟩ := exists_actual_nonsimple_record_whole_carrier_threshold
    A hcA W₀ X β hst γ hγ
  let Q := recordPiece B hc l q.catalogue q.simple q.disjoint β q.root
  let κ := nativeEdges B hc l q.catalogue
  let hi := nativeEdges_injective B hc l q.catalogue
  let hs := nativeEdges_simple B hc l q.catalogue q.simple
  let hd := nativeEdges_disjoint B hc l q.catalogue q.disjoint
  have hYMin : MinimalCarrierImage B γ (Y.point '' intrinsicInterior Y.model) := by
    refine ⟨Y₀.contains γ (Finset.mem_singleton_self γ), ?_⟩
    intro E ER EB hContains
    apply Y₀.minimal E ER EB
    intro α hα
    obtain rfl := Finset.mem_singleton.mp hα
    exact hContains
  have hQR : IntrinsicRegionData B Q := pieceAt_region B hc l κ hi hs hd β q.root
  have hQB : IntrinsicBoundaryData B Q := pieceAt_boundaryData B hc l κ hi hs hd β q.root
  have hImage : Y.point '' intrinsicInterior Y.model = Q.point '' intrinsicInterior Q.model :=
    (hYMin.2 Q hQR hQB hQMin.1).antisymm (hQMin.2 Y Y₀.region Y₀.boundary hYMin.1)
  have hNonempty : (intrinsicInterior Y.model).Nonempty := by
    obtain ⟨x, hx⟩ := primitive_trace_nonempty B γ
    obtain ⟨y, hy, _⟩ := hYMin.1 hx
    exact ⟨y, hy⟩
  obtain ⟨completion⟩ := IntrinsicCompletion.same_actual_open_image_completion hc Y Q hNonempty hImage
  let e := IntrinsicCompletion.slotEquiv completion
  have hSlots : Y.model.boundaries = Q.model.boundaries := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e
  let native := CoherentLift.primitiveEquiv B.surface hc B.curves l
  have hLabel (j : Fin Y.model.boundaries) :
      Y.primitiveProjection (Y.boundary.curve j) = Q.primitiveProjection (Q.boundary.curve (e j)) := by
    apply native.injective
    apply FinitePrimitive.primitive_trace_injective l.group
    apply Set.image_injective.mpr (sourceIsometry B.surface hc l).injective
    rw [primitiveEquiv_trace, primitiveEquiv_trace]
    exact IntrinsicCompletion.slotEquiv_ambient_trace completion j
  have hLength : boundaryLength Y.boundary = boundaryLength Q.boundary := by
    calc
      _ = ∑ j : Fin Y.model.boundaries, Q.model.curves.length (Q.boundary.curve (e j)) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Y.length_preserved, ← Q.length_preserved, hLabel j]
      _ = _ := Equiv.sum_comp e (fun j => Q.model.curves.length (Q.boundary.curve j))
  have hPerimeter : boundaryLength Q.boundary ≤ 2 * B.curves.length γ :=
    hLength ▸ actualNonsimpleSupport_boundaryLength_le B hc l γ hγ
  let z := (B.curves.representative γ).axis 0
  let s : Finset B.curves.Primitive := {γ}
  let hz : B.surface.project z ∈ carrier B s := singleton_axis_point B γ
  let N := actualPrimitiveNetwork B hc l γ
  let : PreconnectedSpace N.support := actualPrimitiveNetwork_preconnected B hc l γ
  let hN : N.support = carrier B s := actualPrimitiveNetwork_support_carrier B hc l γ
  let hNon : 2 ≤ s.card ∨ ∃ α ∈ s, ¬ SimpleTrace B α :=
    Or.inr ⟨γ, Finset.mem_singleton_self γ, hγ⟩
  let F₁ := CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
  let hs₁ := CorePI1.actualBoundaryCut_simple B hc l s z hz N hN hNon
  let hd₁ := CorePI1.actualBoundaryCut_disjoint B hc l s z hz N hN hNon
  let hz₁ := CorePI1.actualBoundaryCut_point B hc l s z hz N hN hNon
  let F₀ := FiniteCut.MarkedCut.orderedCut l.group κ
  let hs₀ := FiniteCut.MarkedCut.orderedCut_simple l.group κ hs
  let hd₀ := FiniteCut.MarkedCut.orderedCut_disjoint l.group κ hd
  let HF := source_lift_finite_area B.surface hc l
  let vertex := (FiniteCut.MarkedCut.componentEquiv l.group κ hi hs hd HF β).symm q.root
  let Y₁ := FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F₁ z hz₁ HF hs₁ hd₁
  let Q₀ := FiniteCut.GlobalFactory.piece l.group F₀ HF hs₀ hd₀ vertex
  have hYS : Y = IntrinsicULift.sourcePiece B hc l Y₁ :=
    CorePI1.actualCorePiece_as_sourceCut B hc l s z hz N hN hNon
  have hQS : Q = IntrinsicULift.sourcePiece B hc l Q₀ := rfl
  have hLifted : Q₀.point '' intrinsicInterior Q₀.model = Y₁.point '' intrinsicInterior Y₁.model := by
    apply Set.image_injective.mpr (sourceIsometry B.surface hc l).injective
    rw [← IntrinsicULift.sourcePiece_image B hc l Q₀,
      ← IntrinsicULift.sourcePiece_image B hc l Y₁, ← hQS, ← hYS]
    exact hImage.symm
  have hCusps : Y.model.cusps = Q.model.cusps := by
    have hComponents : FiniteCut.GlobalFactory.componentImage l.group F₀ vertex =
        FiniteCut.ambientComponentImage l.group F₁ z := by
      change FiniteCut.ambientComponentImage l.group F₀
        (FiniteCut.GlobalFactory.lift l.group F₀ vertex) = _
      rw [← FiniteCut.IntrinsicBoundary.ambient_image_interior l.group F₀
        (FiniteCut.GlobalFactory.lift l.group F₀ vertex)
        (FiniteCut.GlobalFactory.lift_mem l.group F₀ vertex) HF hs₀ hd₀]
      change Q₀.point '' intrinsicInterior Q₀.model = _
      rw [hLifted]
      exact FiniteCut.IntrinsicBoundary.ambient_image_interior l.group F₁ z hz₁ HF hs₁ hd₁
    rw [hYS, hQS]
    exact (FiniteCut.GlobalFactory.piece_cusps_eq_of_sameImage l.group F₀ F₁ HF
      hs₀ hd₀ hs₁ hd₁ vertex z hz₁ hComponents).symm
  have hArea : Y.model.surface.area univ = Q.model.surface.area univ := by
    calc
      _ = B.surface.area (Y.point '' intrinsicInterior Y.model) := Y₀.region.area_image.symm
      _ = B.surface.area (Q.point '' intrinsicInterior Q.model) := congrArg B.surface.area hImage
      _ = _ := hQR.area_image
  rw [Y.model.gauss_bonnet, Q.model.gauss_bonnet] at hArea
  have hEulerReal := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hArea
  have hEuler : Y.model.negativeEuler = Q.model.negativeEuler := by
    have h : (Y.model.negativeEuler : ℝ) = (Q.model.negativeEuler : ℝ) := by
      nlinarith only [hEulerReal, Real.pi_pos]
    exact_mod_cast h
  have hGenus : Y.model.genus = Q.model.genus := by
    have hY := Y.model.euler_eq
    have hQ := Q.model.euler_eq
    omega
  exact ⟨Y₀, q, hImage, hGenus, hCusps, hSlots, ⟨e, hLabel⟩, hPerimeter⟩

end WP.V5.Stage1.NonsimpleArea
