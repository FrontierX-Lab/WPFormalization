import Papers.WP.Proof.Local.DisjointCarriers.ActualNonsimpleConverse
import Papers.WP.Proof.Topology.ActualNaturalChainMetric

/-! The original realizable carrier cut is reglued through its physical
opposite half-sides. The finite-chain distance is the original ambient
metric and the whole two recovered carrier interiors use that metric. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.DisjointCarriers
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.FinitePrimitive WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open FiniteCut.OppositeRegluing FiniteCut.MetricRegluing

variable (B : BorderedGeometry.{uB,vB}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n k : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (kappa : Fin k → Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀ i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))

local notation "HF" => source_lift_finite_area B.surface hc l
local notation "D" => cutData B hc l kappa hi hs hd beta
local notation "Q" c:max => pieceAt B hc l kappa hi hs hd beta c
local notation "R" => Reglued l.group kappa hi hs hd HF beta
local notation "S" => pairingSetoid l.group kappa hi hs hd HF beta

/-- Regluing by the independent finite-chain metric recovers the actual
original physical surface, after transport through the same SL lift. -/
def actualCutRegluingIsometry : R ≃ᵢ B.surface.Point :=
  (regluingIsometry l.group kappa hi hs hd HF beta).trans (CoherentLift.sourceIsometry B.surface hc l)

/-- A point of the actual (universe-lifted) original bordered piece gives
its literal class in the opposite-side quotient. -/
def actualRegluedPiecePoint (c : Fin (D).components) (q : (Q c).model.surface.Point) : R :=
  Quotient.mk (S) ⟨c,q.down⟩

theorem actual_cut_regluing_piece_point (c : Fin (D).components) (q : (Q c).model.surface.Point) :
    actualCutRegluingIsometry B hc l beta kappa hi hs hd
      (actualRegluedPiecePoint B hc l beta kappa hi hs hd c q) = (Q c).point q := rfl

/-- The two literal opposite half-sides agree point by point at the
original geodesic, using their actual common length coordinate. -/
theorem actual_cut_regluing_opposite_sides (e : Fin k) (j : Fin 2) (t : ℝ) :
    actualCutRegluingIsometry B hc l beta kappa hi hs hd
      (Quotient.mk (S) (side l.group kappa hi hs hd HF beta e j t)) =
      B.surface.project ((Classes.representative l.group (kappa e)).axis t) := by
  change CoherentLift.sourceIsometry B.surface hc l
    (regluingIsometry l.group kappa hi hs hd HF beta
      (Quotient.mk (S) (side l.group kappa hi hs hd HF beta e j t))) = _
  rw [regluingIsometry_side,CoherentLift.sourceIsometry_projection]

/-- On this same physical regluing, a cut component's original interior
is the image of its literal interior classes. -/
theorem actual_cut_regluing_interior_image (c : Fin (D).components) :
    actualCutRegluingIsometry B hc l beta kappa hi hs hd ''
      (actualRegluedPiecePoint B hc l beta kappa hi hs hd c '' intrinsicInterior (Q c).model) =
      (Q c).point '' intrinsicInterior (Q c).model := by
  rw [Set.image_image]
  rfl

/-- The specific common cut of T.1 reglues to the same original surface.
Both marked carrier interiors and the common boundary sides are recovered
inside the independent finite-chain metric quotient. -/
theorem actual_nonsimple_pair_metric_regluing {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    let SP := originalSupportingPieces B hc l
    let Y := nonsimpleCarrierImage B hc l γ hγ
    let Z := nonsimpleCarrierImage B hc l δ hδ
    let hYZ := actual_nonsimple_carrier_images_disjoint B hc l γ δ hγ hδ hTraces
    let U := boundaryCatalogue B (normalizedPiece B hc l SP Y)
    let V := boundaryCatalogue B (normalizedPiece B hc l SP Z)
    let F := U ∪ V
    let kappa := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    let hs := nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l SP SP Y Z)
    let hd := nativeEdges_disjoint B hc l F (fun a ha b hb hab =>
      disjoint_carrier_union_catalogue_disjoint B hc l SP SP Y Z hYZ a b ha hb hab)
    let data := cutData B hc l kappa hi hs hd beta
    let E := actualCutRegluingIsometry B hc l beta kappa hi hs hd
    ∃ c d : Fin data.components, c ≠ d ∧
      E '' (actualRegluedPiecePoint B hc l beta kappa hi hs hd c '' intrinsicInterior
        (pieceAt B hc l kappa hi hs hd beta c).model) = Y.val ∧
      E '' (actualRegluedPiecePoint B hc l beta kappa hi hs hd d '' intrinsicInterior
        (pieceAt B hc l kappa hi hs hd beta d).model) = Z.val ∧
      ∀ e : Fin F.card, sourceCurve B hc l kappa e ∈ U ∩ V →
        ∃ b b' : Fin 2, b ≠ b' ∧ data.edgeVertex (e,b) = c ∧ data.edgeVertex (e,b') = d ∧
          ∀ t : ℝ,
            Quotient.mk (pairingSetoid l.group kappa hi hs hd HF beta)
              (side l.group kappa hi hs hd HF beta e b t) =
            Quotient.mk (pairingSetoid l.group kappa hi hs hd HF beta)
              (side l.group kappa hi hs hd HF beta e b' t) := by
  intro SP Y Z hYZ U V F kappa hi hs hd data E
  obtain ⟨_,_,_,_,_,c,d,hcd,hY,hZ,_,hSlots⟩ := actual_nonsimple_pair_joint_cut B hc l beta γ δ hγ hδ hTraces
  refine ⟨c,d,hcd,(actual_cut_regluing_interior_image B hc l beta kappa hi hs hd c).trans hY.symm,
    (actual_cut_regluing_interior_image B hc l beta kappa hi hs hd d).trans hZ.symm,?_⟩
  intro e he
  obtain ⟨b,b',hne,hbc,hbd⟩ := (hSlots e).mp he
  refine ⟨b,b',hne,hbc,hbd,fun t => E.injective ?_⟩
  exact (actual_cut_regluing_opposite_sides B hc l beta kappa hi hs hd e b t).trans
    (actual_cut_regluing_opposite_sides B hc l beta kappa hi hs hd e b' t).symm

variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Psi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)
  (h : DeckRegularity B.surface)

include W0 h in
/-- In the actual isometric regluing of two distinct filled children the
original ambient geodesics recover the two original minimal carriers. -/
theorem actual_regluing_recovers_both_carrier_interiors
    (c d : Fin (D).components) (hcd : c ≠ d)
    (α : (Q c).model.curves.Primitive) (β : (Q d).model.curves.Primitive)
    (hα : FullFilling (Q c).model (Q c).boundary α)
    (hβ : FullFilling (Q d).model (Q d).boundary β) :
    let γ := (Q c).primitiveProjection α
    let δ := (Q d).primitiveProjection β
    let E := actualCutRegluingIsometry B hc l beta kappa hi hs hd
    ∃ (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ),
      E '' (actualRegluedPiecePoint B hc l beta kappa hi hs hd c '' intrinsicInterior (Q c).model) =
        (nonsimpleCarrierImage B hc l γ hγ).val ∧
      E '' (actualRegluedPiecePoint B hc l beta kappa hi hs hd d '' intrinsicInterior (Q d).model) =
        (nonsimpleCarrierImage B hc l δ hδ).val ∧
      Disjoint (B.curves.trace γ) (B.curves.trace δ) := by
  obtain ⟨hγ,hδ,hY,hZ,hDisjoint⟩ := actual_joint_cut_filled_children_recover_carriers W0 B hc h l beta
    kappa hi hs hd c d hcd α β hα hβ
  exact ⟨hγ,hδ,(actual_cut_regluing_interior_image B hc l beta kappa hi hs hd c).trans hY.symm,
    (actual_cut_regluing_interior_image B hc l beta kappa hi hs hd d).trans hZ.symm,hDisjoint⟩

end WP.V5.Stage1.DisjointCarriers
