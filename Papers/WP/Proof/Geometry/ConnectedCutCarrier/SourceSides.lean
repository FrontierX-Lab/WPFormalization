import Papers.WP.Proof.Geometry.ConnectedCutCarrier.Sides

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups BigOperators
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l

/-- The complete class bijection restricts to the literal finite original
cut labels, with an actual inverse, not a new selected label family. -/
def cutLabelEquiv (F : Finset B.curves.Primitive) :
    F ≃ WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F where
  toFun c := ⟨(e) c.val, Finset.mem_map.mpr ⟨c.val, c.property, rfl⟩⟩
  invFun c := ⟨(e).symm c.val, by
    obtain ⟨γ, hγ, he⟩ := Finset.mem_map.mp c.property
    change (e) γ = c.val at he
    rw [← he, Equiv.symm_apply_apply]
    exact hγ⟩
  left_inv c := Subtype.ext ((e).symm_apply_apply c.val)
  right_inv c := Subtype.ext ((e).apply_symm_apply c.val)

variable (F : Finset B.curves.Primitive)
  (hs : ∀ γ ∈ F, Set.InjOn (B.surface.project ∘ (B.curves.representative γ).axis)
    (Ico 0 (B.curves.length γ)))
  (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (B.curves.trace γ) (B.curves.trace δ))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F))

local notation "FSL" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F

local notation "HS" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs
local notation "HD" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd
local notation "HF" => WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l
local notation "Q" => WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd z hz
local notation "R" => FiniteCut.IntrinsicBoundary.boundaryRealization l.group FSL z hz HF HS HD

include hc l hs hd z hz

/-- Formal sides of the SAME actual original-universe cut piece embed into
ORIGINAL source cut classes times Bool, retaining the two possible sides. -/
def sourceSideEmbedding : Fin (Q).model.boundaries ↪ (F × Bool) :=
  (formalSideEmbedding l.group FSL z hz HF HS HD).trans
    ((cutLabelEquiv B hc l F).symm.prodCongr (Equiv.refl Bool)).toEmbedding

theorem sourceSideEmbedding_class (j : Fin (Q).model.boundaries) :
    (sourceSideEmbedding B hc l F hs hd z hz j).1.val =
      (Q).primitiveProjection ((Q).boundary.curve j) := by
  have he := FiniteCut.IntrinsicBoundary.boundary_projection_original
    l.group FSL z hz HF HS HD j
  exact congrArg (e).symm he.symm

theorem sourcePiece_boundary_mem (j : Fin (Q).model.boundaries) :
    (Q).primitiveProjection ((Q).boundary.curve j) ∈ F := by
  rw [← sourceSideEmbedding_class]
  exact (sourceSideEmbedding B hc l F hs hd z hz j).1.property

/-- Real physical lengths agree with the source label carried by each
actual formal side, even when two sides share their ambient class. -/
theorem sourceSideEmbedding_length (j : Fin (Q).model.boundaries) :
    (Q).model.curves.length ((Q).boundary.curve j) =
      B.curves.length (sourceSideEmbedding B hc l F hs hd z hz j).1.val := by
  rw [sourceSideEmbedding_class]
  exact ((Q).length_preserved ((Q).boundary.curve j)).symm

theorem sourcePiece_boundary_count : (Q).model.boundaries ≤ 2 * F.card := by
  have h := FiniteCut.finite_cut_boundary_count_le l.group FSL HS HD z hz
  change (Q).model.boundaries ≤ 2 * (FSL).card at h
  simpa only [WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_card] using h

/-- Honest generic cut-side perimeter bound. It gives 4rL after only an
RN distinct-geodesic 2rL bound; the sharper 2rL needs the surviving-cycle
injection and is NOT claimed by this generic two-side argument. -/
theorem sourcePiece_boundaryLength_le_twice_cut_length :
    boundaryLength (Q).boundary ≤ 2 * ∑ γ ∈ F, B.curves.length γ := by
  change boundaryLength R ≤ _
  have h := finiteCut_boundaryLength_le_twice_cut_length l.group FSL z hz HF HS HD
  exact h.trans_eq (congrArg (fun x : ℝ => 2 * x)
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_total_length B.surface hc B.curves l F))

end WP.V5.Stage1.ConnectedCut
