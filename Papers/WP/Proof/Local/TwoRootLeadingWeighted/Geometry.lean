import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Coordinates
import Papers.WP.Proof.Local.TwoRootKernelFold.Volumes
import Papers.WP.Proof.Combinatorics.LeadingLimit.Model

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical BigOperators
namespace WP.V5.Stage1.TwoRootWeighted
open Set MeasureTheory WP.External WP.Critical WP.V5.Local WP.V5.Local.CutSlot
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight
open WP.V5.GenuineChildCut WP.V5.RootRegularity WP.V5.CutEdgeReindex
open WP.V5.Stage1.SkeletonSeries WP.V5.ExteriorSource WP.V5.Stage1.TwoRootLeading

variable {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
local notation "S2" => twoRootSkeleton p (Equiv.refl _)

/-- Splitting the bookkeeping root leaves each actual exterior side untouched. -/
def outsideLab (b : Block p) :
    Fin b.val.card ≃ {q : Fin (Fintype.card p.Edge) × Fin 2 //
      (S2).edgeVertex q = Fin.castSucc (outer p b)} :=
  (exteriorLab p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) b).trans
    (Equiv.subtypeEquivRight (fun q => (outside_edge_iff p b q).symm))

theorem outside_slot_length (b : Block p)
    (x : Fin (Fintype.card p.Edge)→ℝ) (i : Fin b.val.card) :
    x (outsideLab p b i).val.1 =
      p.slotLengths (fun e=>x (edgeLab p e)) (blockEnum p b i).val :=
  exterior_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i) b x i

/-- Product of the actual physical boundary coordinates, in the original block slots. -/
theorem outside_physical_product (b : Block p)
    (y : PositiveLengths (Fintype.card p.Edge)) (f : ℝ→ℝ) :
    (∏i, f (physicalLengths (S2) y.val (Fin.castSucc (outer p b)) i)) =
      ∏s∈b.val, f ((sourceRootLengths p y).val s) := by
  let e := (outsideLab p b).trans (sideLab (S2) (Fin.castSucc (outer p b))).symm
  have he := Equiv.prod_comp e
    (fun i=>f (physicalLengths (S2) y.val (Fin.castSucc (outer p b)) i))
  calc
    _ = ∏i : Fin b.val.card, f (y.val (outsideLab p b i).val.1) := by
      rw [←he]
      apply Finset.prod_congr rfl
      intro i _
      simp only [e, Equiv.trans_apply, physicalLengths, Equiv.apply_symm_apply]
    _ = ∏i : Fin b.val.card, f ((sourceRootLengths p y).val (blockEnum p b i).val) := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg f (outside_slot_length p b y.val i)
    _ = _ := by
      have hh := Equiv.prod_comp (blockEnum p b)
        (fun s : {s : Fin (k1+k2) // s∈b.val} => f ((sourceRootLengths p y).val s.val))
      exact hh.trans (Finset.prod_coe_sort b.val (fun s=>f ((sourceRootLengths p y).val s)))

theorem outside_physical_singleton (b : Block p) (s : Fin (k1+k2))
    (hb : b.val={s}) (y : PositiveLengths (Fintype.card p.Edge))
    (i : Fin ((S2).degree (Fin.castSucc (outer p b)))) :
    physicalLengths (S2) y.val (Fin.castSucc (outer p b)) i =
      (sourceRootLengths p y).val s := by
  obtain ⟨t,ht⟩ := (outsideLab p b).surjective
    (sideLab (S2) (Fin.castSucc (outer p b)) i)
  have hs : (blockEnum p b t).val=s := by
    have hsub : b.val ⊆ {s} := by rw [hb]
    exact Finset.mem_singleton.mp (hsub (blockEnum p b t).property)
  change y.val (sideLab (S2) (Fin.castSucc (outer p b)) i).val.1 = _
  rw [←ht]
  exact (outside_slot_length p b y.val t).trans
    (congrArg (sourceRootLengths p y).val hs)

end WP.V5.Stage1.TwoRootWeighted
