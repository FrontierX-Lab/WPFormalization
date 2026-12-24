import Papers.WP.Proof.Local.SpherePlanarAllocation.Pattern

/-! The actual singleton block is labelled by its ORIGINAL physical slot.
All cusp allocations are transported exactly, with their unstable minimum. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereAllocation
open WP.V5.Local WP.V5.ExteriorSource WP.V5.SourceSlotRealization
variable {k n a : ℕ} (p : SlotPattern k)

def slotBlockEquiv (E : ExteriorAllocation p 0 n 0 a) : Fin k ≃ Block p :=
  Equiv.ofBijective (fun i => ⟨{i},by
      rw [spherical_blocks_eq_singletons p E.val.1 E.val.2 E.property]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨by
      intro i j h
      exact Finset.singleton_injective (congrArg Subtype.val h),by
      intro b
      obtain ⟨i,hi⟩ := Finset.card_eq_one.mp (spherical_block_card_one p E.val.1 E.val.2 E.property b)
      exact ⟨i,Subtype.ext hi.symm⟩⟩

theorem slotBlockEquiv_val (E : ExteriorAllocation p 0 n 0 a) (i : Fin k) :
    (slotBlockEquiv p E i).val={i} := rfl

/-- Literal cap cusp vector: every stable planar one-boundary component has
at least two ORIGINAL cusp labels, and the total uses the same ambient n. -/
def CapCuspVectors (k n a : ℕ) :=
  {m : Fin k→ℕ // (∑i,m i)+a=n ∧ ∀i,2 ≤ m i}

instance capCuspVectorsFinite (k n a : ℕ) : Finite (CapCuspVectors k n a) := by
  let f : CapCuspVectors k n a→(Fin k→Fin (n+1)) := fun m i =>
    ⟨m.val i,by
      have hs := m.property.1
      have hi := Finset.single_le_sum (fun i _ => Nat.zero_le (m.val i)) (Finset.mem_univ i)
      omega⟩
  apply Finite.of_injective f
  intro m q he
  apply Subtype.ext
  funext i
  exact congrArg (fun v : Fin k→Fin (n+1) => (v i).val) he

/-- Exact allocation equivalence, not a scalar generating-function model.
E0 only fixes the same canonical singleton block labelling of p. -/
def capAllocationEquiv (E0 : ExteriorAllocation p 0 n 0 a) :
    ExteriorAllocation p 0 n 0 a ≃ CapCuspVectors k n a where
  toFun E := ⟨fun i => E.val.2 (slotBlockEquiv p E0 i),by
    refine ⟨?_,?_⟩
    · rw [(slotBlockEquiv p E0).sum_comp]
      exact E.property.1
    · intro i
      exact spherical_cap_cusps p E.val.1 E.val.2 E.property _⟩
  invFun m := ⟨((fun _ => 0),(fun b => m.val ((slotBlockEquiv p E0).symm b))),by
    refine ⟨?_,?_,?_⟩
    · rw [((slotBlockEquiv p E0).symm).sum_comp]
      exact m.property.1
    · have h := spherical_euler_rigidity p E0.val.1 E0.val.2 E0.property
      simp only [Nat.cast_zero,Finset.sum_const_zero]
      omega
    · intro b
      have hc := spherical_block_card_one p E0.val.1 E0.val.2 E0.property b
      have hm := m.property.2 ((slotBlockEquiv p E0).symm b)
      change (1:ℤ) ≤ 2*(0:ℤ)+(m.val ((slotBlockEquiv p E0).symm b):ℤ)+b.val.card-2
      rw [hc]
      omega⟩
  left_inv E := by
    apply Subtype.ext
    apply Prod.ext
    · funext b
      exact (spherical_euler_rigidity p E.val.1 E.val.2 E.property).2.2.2 b |>.symm
    · funext b
      exact congrArg E.val.2 ((slotBlockEquiv p E0).apply_symm_apply b)
  right_inv m := by
    apply Subtype.ext
    funext i
    exact congrArg m.val ((slotBlockEquiv p E0).symm_apply_apply i)

theorem capAllocationEquiv_cusps (E0 E : ExteriorAllocation p 0 n 0 a) (i : Fin k) :
    (capAllocationEquiv p E0 E).val i=E.val.2 (slotBlockEquiv p E0 i) := rfl

end WP.V5.Stage1.SphereAllocation
