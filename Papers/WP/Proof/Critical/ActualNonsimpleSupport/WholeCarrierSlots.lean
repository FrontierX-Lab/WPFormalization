import Papers.WP.Proof.Critical.ActualNonsimpleSupport.WholeCarrier
import Papers.WP.Proof.Geometry.ActualIntrinsicCompletion.Completion
import Papers.WP.Proof.Topology.IntrinsicCompletion.SlotTransport
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! The original normalized carrier and its orbit record have the same
formal boundary slots, including both copies of each self-paired seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open scoped BigOperators UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.NonsimpleArea
open Set WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortSingleCurveMinimalityGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Stage1.CoherentLift
open WP.V5.BoundedCodes WP.V5.CutFullSupport
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

/-- The physical star record used in orbital integration has exactly the
length and multiplicities of the normalized singleton support in J.2(i).
The same-image intrinsic completion transports entire formal circles. -/
theorem original_nonsimple_carrier_slots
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
    ∃ (Y : SingleCurvePieceData B γ) (q : StarRecord B (hcA g n X) l β),
      let D := recordDescriptor B (hcA g n X) l q.catalogue q.simple q.disjoint β
      let Q := recordPiece B (hcA g n X) l q.catalogue q.simple q.disjoint β q.root
      Y.piece.point '' intrinsicInterior Y.piece.model = Q.point '' intrinsicInterior Q.model ∧
      (∃ e : Fin Y.piece.model.boundaries ≃ Fin Q.model.boundaries,
        ∀ i, Y.piece.primitiveProjection (Y.piece.boundary.curve i) =
          Q.primitiveProjection (Q.boundary.curve (e i))) ∧
      boundaryLength Y.piece.boundary = boundaryLength Q.boundary ∧
      boundaryLength Q.boundary ≤ 2 * B.curves.length γ ∧
      ((∃ c : Fin D.components, c ≠ q.root ∧ Stable (D.genus c) (D.boundaryCount c)) →
        1 ≤ Q.model.boundaries) := by
  intro B l
  let hc := hcA g n X
  obtain ⟨Y, q, hImage, _, _, _, hPerimeter, _, hPositive, _⟩ :=
    original_nonsimple_carrier_geometry A hcA W₀ X β hst γ hγ
  let Q := recordPiece B hc l q.catalogue q.simple q.disjoint β q.root
  have hNonempty : (intrinsicInterior Y.piece.model).Nonempty := by
    obtain ⟨p, hp⟩ := WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
    obtain ⟨x, hx, _⟩ := Y.contains hp
    exact ⟨x, hx⟩
  obtain ⟨completion⟩ :=
    IntrinsicCompletion.same_actual_open_image_completion hc Y.piece Q hNonempty hImage
  let e := IntrinsicCompletion.slotEquiv completion
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  let native := CoherentLift.primitiveEquiv B.surface hc B.curves l
  have hLabel (i : Fin Y.piece.model.boundaries) :
      Y.piece.primitiveProjection (Y.piece.boundary.curve i) =
        Q.primitiveProjection (Q.boundary.curve (e i)) := by
    apply native.injective
    apply FinitePrimitive.primitive_trace_injective l.group
    apply Set.image_injective.mpr (sourceIsometry B.surface hc l).injective
    rw [primitiveEquiv_trace, primitiveEquiv_trace]
    exact IntrinsicCompletion.slotEquiv_ambient_trace completion i
  have hTotal : boundaryLength Y.piece.boundary = boundaryLength Q.boundary := by
    calc
      _ = ∑ i : Fin Y.piece.model.boundaries,
          Q.model.curves.length (Q.boundary.curve (e i)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Y.piece.length_preserved, ← Q.length_preserved, hLabel i]
      _ = _ := Equiv.sum_comp e (fun i => Q.model.curves.length (Q.boundary.curve i))
  refine ⟨Y, q, hImage, ⟨e, hLabel⟩, hTotal, hTotal ▸ hPerimeter, ?_⟩
  intro hExterior
  have hSlots := Fintype.card_congr e
  simp only [Fintype.card_fin] at hSlots
  exact hSlots ▸ hPositive hExterior

end WP.V5.Stage1.NonsimpleArea
