import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Geometry
import Papers.WP.Proof.Coefficients.V5CapFunctional.Planar

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootWeighted
open Set WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.ExteriorSource
open WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.ActualBoundaryGraph WP.Task2.CoefficientsWindows
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
variable {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

theorem exterior_vertex_injective : Function.Injective (fun b : Block p=>Fin.castSucc (outer p b)) := by
  intro b c h
  have h1 := Fin.castSucc_inj.mp h
  change (vertexLab p) (Sum.inr b)=(vertexLab p) (Sum.inr c) at h1
  exact Sum.inr.inj ((vertexLab p).injective h1)

/-- Actual cap vertices are exactly all original blocks except the double block. -/
def capBlocks (B : Block p) :
    {c : Block p // c≠B} ≃ {w // w∈capVertices (roots p) (Fin.castSucc (outer p B))} :=
  Equiv.ofBijective (fun c=>⟨Fin.castSucc (outer p c.val),
    Finset.mem_erase.mpr ⟨fun h=>c.property (exterior_vertex_injective p h),
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,outside_not_roots p c.val⟩⟩⟩)
    ⟨by
      intro b c h
      apply Subtype.ext
      exact exterior_vertex_injective p (congrArg Subtype.val h),by
      intro w
      have hn := (Finset.mem_sdiff.mp (Finset.mem_erase.mp w.property).2).2
      obtain ⟨c,hc⟩ := outside_eq_outer p w.val hn
      have hne : c≠B := by
        intro h
        exact (Finset.mem_erase.mp w.property).1 (hc.trans (congrArg (fun c=>Fin.castSucc (outer p c)) h))
      exact ⟨⟨c,hne⟩,Subtype.ext hc.symm⟩⟩

variable (B : Block p) (hOther : ∀ c : Block p,c≠B→c.val.card=1)

def otherSlot (c : {c : Block p // c≠B}) : Fin (k1+k2) :=
  (Finset.card_eq_one.mp (hOther c.val c.property)).choose

theorem other_block_singleton (c : {c : Block p // c≠B}) :
    c.val.val={otherSlot p B hOther c} :=
  (Finset.card_eq_one.mp (hOther c.val c.property)).choose_spec

theorem other_slot_notMem (c : {c : Block p // c≠B}) :
    otherSlot p B hOther c∉B.val := by
  intro h
  have hd := p.blocks_disjoint c.val.property B.property
    (fun he=>c.property (Subtype.ext he))
  exact Finset.disjoint_left.mp hd
    (by rw [other_block_singleton p B hOther c];simp) h

/-- No label is discarded: the singleton caps biject with all slots outside B. -/
def otherSlots (hp : p.pairs=∅) :
    {c : Block p // c≠B} ≃ {s : Fin (k1+k2) // s∈Finset.univ\B.val} :=
  Equiv.ofBijective (fun c=>⟨otherSlot p B hOther c,
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,other_slot_notMem p B hOther c⟩⟩)
    ⟨by
      intro b c he
      apply Subtype.ext
      apply Subtype.ext
      rw [other_block_singleton p B hOther b,other_block_singleton p B hOther c]
      exact congrArg (fun s=>({s} : Finset (Fin (k1+k2)))) (congrArg Subtype.val he),by
      intro s
      have hs : s.val∈p.externalSlots := by simp [SlotPattern.externalSlots,hp]
      let c := blockOf p ⟨s.val,hs⟩
      have hc : s.val∈c.val := blockOf_mem p ⟨s.val,hs⟩
      have hn : c≠B := by
        intro he
        have hsub : c.val ⊆ B.val := (congrArg Subtype.val he).le
        exact (Finset.mem_sdiff.mp s.property).2 (hsub hc)
      let d : {c : Block p // c≠B} := ⟨c,hn⟩
      have he : s.val=otherSlot p B hOther d := by
        have hsub : c.val ⊆ {otherSlot p B hOther d} :=
          (other_block_singleton p B hOther d).le
        exact Finset.mem_singleton.mp (hsub hc)
      exact ⟨d,Subtype.ext he.symm⟩⟩

def capSlotEquiv (hp : p.pairs=∅) :
    Fin (capVertices (roots p) (Fin.castSucc (outer p B))).card ≃
      {s : Fin (k1+k2) // s∈Finset.univ\B.val} :=
  (capEnum (S2) (roots p) (Fin.castSucc (outer p B))).trans
    ((capBlocks p B).symm.trans (otherSlots p B hOther hp))

theorem cap_original_slot_length (hp : p.pairs=∅)
    (y : PositiveLengths (Fintype.card p.Edge))
    (i : Fin (capVertices (roots p) (Fin.castSucc (outer p B))).card)
    (t : Fin (capDegrees (S2) (roots p) (Fin.castSucc (outer p B)) i)) :
    capLengths (S2) (roots p) (Fin.castSucc (outer p B)) y.val i t =
      (sourceRootLengths p y).val (capSlotEquiv p B hOther hp i).val := by
  let w := capEnum (S2) (roots p) (Fin.castSucc (outer p B)) i
  let c := (capBlocks p B).symm w
  have he : Fin.castSucc (outer p c.val)=w.val :=
    congrArg Subtype.val ((capBlocks p B).apply_symm_apply w)
  have hh := outside_physical_singleton p c.val (otherSlot p B hOther c)
    (other_block_singleton p B hOther c) y
  rw [he] at hh
  exact hh t

include hOther in
/-- The actual cap product has exactly the original non-parent slot factors. -/
theorem candidate_cap_slots (hp : p.pairs=∅)
    (hConn : (S2).Connected)
    (hv : Fin.castSucc (outer p B)∈leadingCandidates (S2) (roots p) (fun _=>0))
    (y : PositiveLengths (Fintype.card p.Edge)) (lam : ℝ) (hlam : 0<lam) :
    capProductValue P G (capVertices (roots p) (Fin.castSucc (outer p B))).card
      (capDegrees (S2) (roots p) (Fin.castSucc (outer p B)))
      (capLengths (S2) (roots p) (Fin.castSucc (outer p B)) y.val)
      (WP.XR (WP.densityY lam)) =
    ∏s∈Finset.univ\B.val,
      (planarCapSeries P G ((sourceRootLengths p y).val s) (WP.XR (WP.densityY lam))).re := by
  have hd := candidate_cap_degrees_one (S2) hConn (roots p) (roots_nonempty p)
    (fun _=>0) (Fin.castSucc (outer p B)) hv
  have hx : WP.XR (WP.densityY lam)∈Ico (0 : ℝ) WP.xCritical := by
    have h := (WP.Analysis.physicalDensitySaddle_spec (lam/2) (by positivity)).1
    rw [show 2*(lam/2)=lam by ring] at h
    exact ⟨h.1.le,h.2⟩
  have hL : ∀i t,0≤capLengths (S2) (roots p) (Fin.castSucc (outer p B)) y.val i t :=
    fun i t=>(y.property _).le
  rw [WP.V5.Stage1.CapFunctional.actual_cap_product_is_planar P G _ _ hd
    (capLengths (S2) (roots p) (Fin.castSucc (outer p B)) y.val) hL _ hx]
  calc
    _ = ∏i : Fin (capVertices (roots p) (Fin.castSucc (outer p B))).card,
      (planarCapSeries P G ((sourceRootLengths p y).val
        (capSlotEquiv p B hOther hp i).val) (WP.XR (WP.densityY lam))).re := by
      apply Finset.prod_congr rfl
      intro i _
      rw [cap_original_slot_length p B hOther hp y]
    _ = _ := by
      exact (Equiv.prod_comp (capSlotEquiv p B hOther hp)
        (fun s=> (planarCapSeries P G ((sourceRootLengths p y).val s.val)
          (WP.XR (WP.densityY lam))).re)).trans
        (Finset.prod_coe_sort (Finset.univ\B.val)
          (fun s=> (planarCapSeries P G ((sourceRootLengths p y).val s)
            (WP.XR (WP.densityY lam))).re))

end WP.V5.Stage1.TwoRootWeighted
