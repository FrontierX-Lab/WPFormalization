import Papers.WP.Proof.Local.BallBorel.ClassicalTopology
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Genuine countable indexed generator tables and all finite group words.
No finite configuration, local finiteness, simplicity or injectivity of
listed generators is assumed. Closure is ALGEBRAIC subgroup generation. -/
noncomputable section
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GeneratorBorel
open WP.V5.Local WP.V5.Local.Representation

abbrev ClosedGeneratorTable :=
  {g : ℕ → PSL2 // IsClosed (Subgroup.closure (Set.range g) : Set PSL2)}

def tableState (q : ClosedGeneratorTable) : SubgroupState :=
  ⟨{toSubgroup := Subgroup.closure (Set.range q.val),isClosed' := q.property}⟩

@[simp] lemma tableState_group (q : ClosedGeneratorTable) :
    (tableState q).group=Subgroup.closure (Set.range q.val) := rfl

lemma measurable_word (w : FreeGroup ℕ) :
    Measurable (fun g : ℕ → PSL2 => FreeGroup.lift g w) := by
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one] using (measurable_const : Measurable (fun _ : ℕ → PSL2 => (1 : PSL2)))
  | of i => simpa only [FreeGroup.lift_apply_of] using (measurable_pi_apply i : Measurable (fun g : ℕ → PSL2 => g i))
  | inv_of i hi =>
    simp only [map_inv]
    exact measurable_inv.comp hi
  | mul a b ha hb =>
    simp only [map_mul]
    exact measurable_mul.comp (ha.prodMk hb)

lemma table_hit_iff (q : ClosedGeneratorTable) (U : Set PSL2) :
    tableState q∈hit U ↔ ∃ w : FreeGroup ℕ,FreeGroup.lift q.val w∈U := by
  change (∃ x,x∈Subgroup.closure (Set.range q.val) ∧ x∈U) ↔ _
  rw [←FreeGroup.range_lift_eq_closure]
  constructor
  · rintro ⟨_,⟨w,rfl⟩,hw⟩
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,⟨w,rfl⟩,hw⟩

end WP.V5.Brownian.BC.GeneratorBorel
