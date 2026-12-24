import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison

/-! An equivariant comparison of two actual cut trees descends to the
literal native downstairs components and their complete piece covers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 680000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut (pieceGroup pieceGroup_le)

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))

include ha hb hE in
/-- Equivariance transports exactly the fibres of the original downstairs
component projection, even when the two deck subgroups are different. -/
theorem originalTransportedDownstairs_fibres (c d : Vertex Γ a) :
    downstairsComponent Λ b (E c) = downstairsComponent Λ b (E d) ↔
      downstairsComponent Γ a c = downstairsComponent Γ a d := by
  rw [Classical.downstairs_component_orbit Λ b hb,Classical.downstairs_component_orbit Γ a ha]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨f.symm g,E.injective (by rwa [hE,f.apply_symm_apply])⟩
  · rintro ⟨g,hg⟩
    exact ⟨f g,(hE g c).symm.trans (congrArg E hg)⟩

include ha hb hE in
/-- The two actual downstairs populations of cut chambers are related by
the original equivariant upstairs map. -/
def originalTransportedDownstairsEquiv : DownstairsVertex Γ a ≃ DownstairsVertex Λ b := by
  let up (y : DownstairsVertex Γ a) := (downstairsComponent_surjective Γ a y).choose
  have hUp (y : DownstairsVertex Γ a) : downstairsComponent Γ a (up y) = y :=
    (downstairsComponent_surjective Γ a y).choose_spec
  let p (y : DownstairsVertex Γ a) := downstairsComponent Λ b (E (up y))
  refine Equiv.ofBijective p ⟨fun x y h => ?_,fun y => ?_⟩
  · exact (hUp x).symm.trans (((originalTransportedDownstairs_fibres Γ Λ a b ha hb f E hE _ _).mp h).trans (hUp y))
  · obtain ⟨z,hz⟩ := downstairsComponent_surjective Λ b y
    let c := E.symm z
    let x := downstairsComponent Γ a c
    refine ⟨x,?_⟩
    have h := (originalTransportedDownstairs_fibres Γ Λ a b ha hb f E hE (up x) c).mpr (hUp x)
    exact h.trans (by dsimp [c]; rwa [E.apply_symm_apply])

include ha hb hE in
/-- The exact downstairs projected component corresponding to a genuine
lift is the projection of its transported lift. -/
theorem originalTransportedDownstairsEquiv_apply (c : Vertex Γ a) :
    originalTransportedDownstairsEquiv Γ Λ a b ha hb f E hE (downstairsComponent Γ a c) =
      downstairsComponent Λ b (E c) :=
  (originalTransportedDownstairs_fibres Γ Λ a b ha hb f E hE _ _).mpr
    (downstairsComponent_surjective Γ a (downstairsComponent Γ a c)).choose_spec

include hE in
/-- The original equivariant upstairs map restricts the ambient group
isomorphism to the actual stabilizers of corresponding chambers. -/
def originalTransportedComponentStabilizerEquiv (c : Vertex Γ a) :
    componentStabilizer Γ a c ≃* componentStabilizer Λ b (E c) where
  toFun g := ⟨f g.val,by
    apply (mem_componentStabilizer_iff Λ b (E c) (f g.val)).mpr
    rw [← hE,(mem_componentStabilizer_iff Γ a c g.val).mp g.property]⟩
  invFun g := ⟨f.symm g.val,by
    apply (mem_componentStabilizer_iff Γ a c (f.symm g.val)).mpr
    apply E.injective
    rw [hE,f.apply_symm_apply]
    exact (mem_componentStabilizer_iff Λ b (E c) g.val).mp g.property⟩
  left_inv g := Subtype.ext (f.symm_apply_apply g.val)
  right_inv g := Subtype.ext (f.apply_symm_apply g.val)
  map_mul' g d := Subtype.ext (map_mul f g.val d.val)

variable (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]
local notation "U" => orderedCut l.group (prescribedNativeTuple Γ l a)
local notation "V" => orderedCut k.group (prescribedNativeTuple Λ k b)

/-- The actual native downstairs components in the two original complete
quotients are matched by the equivariant real cut marking. -/
def originalTransportedNativeVertexEquiv : Components l.group U ≃ Components k.group V :=
  (originalNativeCutDownstairsVertexEquiv Γ l a).trans
    ((originalTransportedDownstairsEquiv Γ Λ a b ha hb f E hE).trans (originalNativeCutDownstairsVertexEquiv Λ k b).symm)

/-- The original native vertex action holds for the literal projected
chambers at any two compatible actual upstairs points. -/
theorem originalTransportedNativeVertexEquiv_factoryVertex (c : Vertex Γ a) (z w : ℍ)
    (hz : z ∈ componentRegion Γ a c) (hw : w ∈ componentRegion Λ b (E c)) :
    originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k
      (factoryVertex l.group U z ((prescribedNativeTuple_cutOpen Γ l a).symm ▸ hz.1)) =
      factoryVertex k.group V w ((prescribedNativeTuple_cutOpen Λ k b).symm ▸ hw.1) := by
  apply (originalNativeCutDownstairsVertexEquiv Λ k b).injective
  change (originalNativeCutDownstairsVertexEquiv Λ k b)
      ((originalNativeCutDownstairsVertexEquiv Λ k b).symm
        (originalTransportedDownstairsEquiv Γ Λ a b ha hb f E hE (originalNativeCutDownstairsVertexEquiv Γ l a _))) = _
  rw [Equiv.apply_symm_apply,originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l a c z hz,
    originalNativeCutDownstairsVertexEquiv_factoryVertex Λ k b (E c) w hw,originalTransportedDownstairsEquiv_apply]

/-- The underlying real matrix groups for the two genuine native pieces
are the restrictions of the original full deck equivalence. -/
def originalTransportedNativePieceEquiv (c : Vertex Γ a) (z w : ℍ)
    (hz : z ∈ componentRegion Γ a c) (hw : w ∈ componentRegion Λ b (E c)) :
    pieceGroup l.group U z ≃* pieceGroup k.group V w :=
  (originalNativePieceStabilizerEquiv Γ l a c z hz).trans
    ((originalTransportedComponentStabilizerEquiv Γ Λ a b f E hE c).trans
      (originalNativePieceStabilizerEquiv Λ k b (E c) w hw).symm)

/-- The arbitrary actual oriented plane marking is equivariant on the
whole real plane for precisely the two original native piece subgroups. -/
theorem originalTransportedNativePieceEquiv_action (c : Vertex Γ a) (z w : ℍ)
    (hz : z ∈ componentRegion Γ a c) (hw : w ∈ componentRegion Λ b (E c)) (G : ℍ ≃ₜ ℍ)
    (hG : ∀ (g : Deck Γ) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (d : pieceGroup l.group U z) (p : ℍ) :
    G ((d : SL(2,ℝ)) • p) = (originalTransportedNativePieceEquiv Γ Λ a b f E hE l k c z w hz hw d : SL(2,ℝ)) • G p := by
  let d₀ : l.group := ⟨d.val,pieceGroup_le l.group U z d.property⟩
  let d₁ := k.equivalence.symm (f (l.equivalence d₀))
  change G ((d₀ : SL(2,ℝ)) • p) = (d₁ : SL(2,ℝ)) • G p
  rw [← lift_action Γ l d₀,hG,← lift_action Λ k d₁]
  rw [show k.equivalence d₁ = f (l.equivalence d₀) from k.equivalence.apply_symm_apply _]

end WP.V5.Local.CutTree
