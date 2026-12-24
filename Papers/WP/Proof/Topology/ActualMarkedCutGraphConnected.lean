import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology BigOperators
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "v" a:max => Equiv.symm α a
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Ω" a:max => componentImage Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))

/-- The actual upstairs pullback of the actual ambient component closure. -/
def componentSupport (a : Fin (D).components) : Set ℍ :=
  OrbitSurface.projection Δ ⁻¹' closure (Ω a)

theorem componentSupport_closed (a : Fin (D).components) :
    IsClosed (componentSupport Δ κ hi hs hd hf β a) :=
  isClosed_closure.preimage (OrbitSurface.continuous_projection Δ)

theorem componentSupport_nonempty (a : Fin (D).components) :
    (componentSupport Δ κ hi hs hd hf β a).Nonempty :=
  ⟨z a, subset_closure ⟨z a, mem_cutComponent Δ F _ (lift_mem Δ F _), rfl⟩⟩

/-- Every cut point is covered using an already proved whole original line frontier. -/
theorem componentSupport_cover (p : ℍ) :
    ∃ a : Fin (D).components, p ∈ componentSupport Δ κ hi hs hd hf β a := by
  by_cases hp : p ∈ cutOpen Δ F
  · let w := factoryVertex Δ F p hp
    refine ⟨α w, ?_⟩
    change OrbitSurface.projection Δ p ∈ closure (componentImage Δ F ((α).symm (α w)))
    rw [(α).symm_apply_apply]
    exact subset_closure ((componentImage_iff Δ F w ⟨_, hp⟩).mpr rfl)
  · have hpCut : p ∈ upstairsCut Δ F := not_not.mp hp
    rw [upstairsCut_eq_orbit_union] at hpCut
    obtain ⟨c, hc⟩ := mem_iUnion.mp hpCut
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hc
    obtain ⟨t, ht⟩ := (mem_axisLift Δ c.val γ p).mp hγ
    obtain ⟨q, hq, _, hL⟩ := exists_adjacent_signed_chamber Δ F hS hD c.val c.property true
    have hx : (Classes.representative Δ c.val).axis t ∈ pieceDomain Δ F q :=
      (pieceDomain_closed Δ F q).frontier_subset
        (hL ((mem_axisLift Δ c.val 1 _).mpr ⟨t, by simp⟩))
    let w := factoryVertex Δ F q hq
    refine ⟨α w, ?_⟩
    change OrbitSurface.projection Δ p ∈ closure (componentImage Δ F ((α).symm (α w)))
    rw [(α).symm_apply_apply, ← factory_image_eq Δ F q hq,
      closure_ambientComponentImage Δ F q hq hS hD]
    refine ⟨_, hx, ?_⟩
    rw [← ht, OrbitSurface.projection_smul]

/-- A lift in one closed piece over the closure of a different open component is frontier. -/
theorem support_lift_frontier (a b : Fin (D).components) (hab : a ≠ b) (x : ℍ)
    (hx : x ∈ C a) (hp : OrbitSurface.projection Δ x ∈ closure (Ω b)) :
    x ∈ frontier (C a) := by
  apply (mem_frontier_iff_notMem_interior hx).mpr
  intro hxi
  rw [pieceDomain_interior_eq_component Δ F _ (lift_mem Δ F _)] at hxi
  have hpa : OrbitSurface.projection Δ x ∈ Ω a := ⟨x, hxi, rfl⟩
  obtain ⟨q, hqa, hqb⟩ := mem_closure_iff.mp hp (Ω a)
    (componentImage_open Δ F _) hpa
  exact Set.disjoint_left.mp
    (componentImages_disjoint Δ F ((α).symm.injective.ne hab)) hqa hqb

theorem original_lift_half_label (w : Components Δ F)
    (i : BoundaryCutLift Δ F (GlobalFactory.lift Δ F w)) :
    markedSideEquiv Δ κ hi hs hd
      ⟨w, boundaryCutLiftComponent Δ F (GlobalFactory.lift Δ F w) i⟩ =
        ((orderedCutEquiv Δ κ hi).symm i.val.1,
          finTwoEquiv.symm (cutLiftSide Δ (GlobalFactory.lift Δ F w) i.val.1.val i.val.2)) := by
  change (Equiv.prodCongr (orderedCutEquiv Δ κ hi).symm finTwoEquiv.symm)
    (finiteCutSideEmbedding Δ F hS hD _ (lift_mem Δ F w) _) = _
  rw [catalog_signature Δ F hS hD _ (lift_mem Δ F w) i]
  rfl

theorem original_lift_vertex (a : Fin (D).components) (i : BoundaryCutLift Δ F (z a)) :
    (D).edgeVertex ((orderedCutEquiv Δ κ hi).symm i.val.1,
      finTwoEquiv.symm (cutLiftSide Δ (z a) i.val.1.val i.val.2)) = a := by
  change α (sideVertex Δ κ hi hs hd _) = a
  rw [← original_lift_half_label Δ κ hi hs hd (v a) i]
  change α (((markedSideEquiv Δ κ hi hs hd).symm
    ((markedSideEquiv Δ κ hi hs hd) ⟨v a, boundaryCutLiftComponent Δ F (z a) i⟩)).1) = a
  rw [Equiv.symm_apply_apply, (α).apply_symm_apply]

/-- Closure intersections really are edges of the same original marked graph. -/
theorem componentSupport_meet_adjacent (a b : Fin (D).components) (hab : a ≠ b)
    (hm : (componentSupport Δ κ hi hs hd hf β a ∩
      componentSupport Δ κ hi hs hd hf β b).Nonempty) :
    (D).AdjacentWithin Finset.univ a b := by
  obtain ⟨p, hpa, hpb⟩ := hm
  have hcla : OrbitSurface.projection Δ p ∈ closure (Ω a) := hpa
  have hclb : OrbitSurface.projection Δ p ∈ closure (Ω b) := hpb
  have hpa' := hcla
  have hpb' := hclb
  change OrbitSurface.projection Δ p ∈ closure (ambientComponentImage Δ F (z a)) at hpa'
  change OrbitSurface.projection Δ p ∈ closure (ambientComponentImage Δ F (z b)) at hpb'
  rw [closure_ambientComponentImage Δ F (z a) (lift_mem Δ F _) hS hD] at hpa'
  rw [closure_ambientComponentImage Δ F (z b) (lift_mem Δ F _) hS hD] at hpb'
  obtain ⟨x, hx, hxp⟩ := hpa'
  obtain ⟨y, hy, hyp⟩ := hpb'
  have hxF := support_lift_frontier Δ κ hi hs hd hf β a b hab x hx (hxp.symm ▸ hclb)
  have hyF := support_lift_frontier Δ κ hi hs hd hf β b a hab.symm y hy (hyp.symm ▸ hcla)
  have hxCut := pieceDomain_frontier_subset_cut Δ F (z a) (lift_mem Δ F _) hxF
  rw [upstairsCut_eq_orbit_union] at hxCut
  obtain ⟨c, hc⟩ := mem_iUnion.mp hxCut
  obtain ⟨γ, hxL⟩ := mem_iUnion.mp hc
  obtain ⟨δ, hδ⟩ := (OrbitSurface.projection_eq_iff Δ x y).mp (hxp.trans hyp.symm)
  have hyL : y ∈ axisLift Δ c.val (δ * γ) := by
    obtain ⟨t, ht⟩ := (mem_axisLift Δ c.val γ x).mp hxL
    apply (mem_axisLift Δ c.val (δ * γ) y).mpr
    exact ⟨t, by rw [mul_smul, ht, hδ]⟩
  let i : BoundaryCutLift Δ F (z a) := ⟨(c, γ),
    cut_lift_whole_frontier Δ F hS hD (z a) (lift_mem Δ F _) c.val c.property γ x hxL hxF⟩
  let j : BoundaryCutLift Δ F (z b) := ⟨(c, δ * γ),
    cut_lift_whole_frontier Δ F hS hD (z b) (lift_mem Δ F _) c.val c.property _ y hyL hyF⟩
  have hne : cutLiftSide Δ (z a) c.val γ ≠ cutLiftSide Δ (z b) c.val (δ * γ) := by
    intro he
    have hΩ := same_side_ambient_image Δ F hS hD (z a) (z b) (lift_mem Δ F _)
      (lift_mem Δ F _) c.val c.property γ (δ * γ) i.property j.property he
    change Ω a = Ω b at hΩ
    have hπa : OrbitSurface.projection Δ (z a) ∈ Ω a :=
      ⟨_, mem_cutComponent Δ F _ (lift_mem Δ F _), rfl⟩
    have hπb : OrbitSurface.projection Δ (z a) ∈ Ω b := hΩ ▸ hπa
    have hv := (lift_component Δ F (v a)).symm.trans ((componentImage_iff Δ F (v b) _).mp hπb)
    exact hab ((α).symm.injective hv)
  have ha := original_lift_vertex Δ κ hi hs hd hf β a i
  have hb := original_lift_vertex Δ κ hi hs hd hf β b j
  refine ⟨Finset.mem_univ a, Finset.mem_univ b, (orderedCutEquiv Δ κ hi).symm c, ?_⟩
  have hzero : finTwoEquiv.symm false = (0 : Fin 2) := rfl
  have hone : finTwoEquiv.symm true = (1 : Fin 2) := rfl
  cases hsa : cutLiftSide Δ (z a) c.val γ <;>
    cases hsb : cutLiftSide Δ (z b) c.val (δ * γ)
  · exact (hne (hsa.trans hsb.symm)).elim
  · left
    constructor
    · simpa only [i, hsa, hzero] using ha
    · simpa only [j, hsb, hone] using hb
  · right
    constructor
    · simpa only [i, hsa, hone] using ha
    · simpa only [j, hsb, hzero] using hb
  · exact (hne (hsa.trans hsb.symm)).elim

/-- The reachable and nonreachable finite closed unions are genuine complementary sets. -/
theorem all_vertices_reachable (a b : Fin (D).components) :
    Relation.ReflTransGen ((D).AdjacentWithin Finset.univ) a b := by
  let R : Fin (D).components → Prop :=
    Relation.ReflTransGen ((D).AdjacentWithin Finset.univ) a
  let W : Set ℍ := ⋃ q : {c : Fin (D).components // R c}, componentSupport Δ κ hi hs hd hf β q.val
  let N : Set ℍ := ⋃ q : {c : Fin (D).components // ¬R c}, componentSupport Δ κ hi hs hd hf β q.val
  have hW : IsClosed W := isClosed_iUnion_of_finite fun _ =>
    componentSupport_closed Δ κ hi hs hd hf β _
  have hN : IsClosed N := isClosed_iUnion_of_finite fun _ =>
    componentSupport_closed Δ κ hi hs hd hf β _
  have hcompl : Wᶜ = N := by
    ext p
    constructor
    · intro hp
      obtain ⟨c, hc⟩ := componentSupport_cover Δ κ hi hs hd hf β p
      have hnc : ¬R c := fun hr => hp (mem_iUnion.mpr ⟨⟨c, hr⟩, hc⟩)
      exact mem_iUnion.mpr ⟨⟨c, hnc⟩, hc⟩
    · intro hp hn
      obtain ⟨c, hc⟩ := mem_iUnion.mp hp
      obtain ⟨d, hd'⟩ := mem_iUnion.mp hn
      apply c.property
      by_cases he : d.val = c.val
      · exact he ▸ d.property
      · exact d.property.tail
          (componentSupport_meet_adjacent Δ κ hi hs hd hf β d.val c.val he ⟨p, hd', hc⟩)
  have hWo : IsOpen W := isClosed_compl_iff.mp (hcompl.symm ▸ hN)
  obtain ⟨p, hp⟩ := componentSupport_nonempty Δ κ hi hs hd hf β a
  have hWne : W.Nonempty := ⟨p, mem_iUnion.mpr ⟨⟨a, Relation.ReflTransGen.refl⟩, hp⟩⟩
  have hWu : W = univ := (show IsClopen W from ⟨hW, hWo⟩).eq_univ hWne
  obtain ⟨q, hq⟩ := componentSupport_nonempty Δ κ hi hs hd hf β b
  have hqW : q ∈ W := hWu.symm ▸ mem_univ q
  obtain ⟨c, hc⟩ := mem_iUnion.mp hqW
  by_cases he : c.val = b
  · exact he ▸ c.property
  · exact c.property.tail
      (componentSupport_meet_adjacent Δ κ hi hs hd hf β c.val b he ⟨q, hc, hq⟩)

theorem cut_connected : (D).ConnectedWithin Finset.univ := by
  refine ⟨?_, fun a _ b _ => all_vertices_reachable Δ κ hi hs hd hf β a b⟩
  obtain ⟨a, _⟩ := componentSupport_cover Δ κ hi hs hd hf β UpperHalfPlane.I
  exact ⟨a, Finset.mem_univ a⟩

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
