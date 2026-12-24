import Papers.WP.Proof.Local.SphereActualCapCoefficients.Kernel

/-! A spherical slot pattern that occurs once admits every sufficiently
large total cusp count, via genuine original labelled cap allocations.
This is only the finite allocation domain, not a geometric gluing law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped Classical BigOperators
namespace WP.V5.Stage1.SphereLimit
open WP.V5.Local WP.V5.ExteriorSource WP.V5.Stage1.SphereAllocation WP.V5.SourceSlotRealization

/-- A concrete all-positive cap cusp vector, with every cap stable. -/
theorem exists_stable_cap_cusp_vector (k a n : ℕ) (hk : 0<k) (hn : a+2*k≤n) :
    ∃m : Fin k→ℕ,(∑i,m i)+a=n ∧ ∀i,2≤ m i := by
  let i0 : Fin k := ⟨0,hk⟩
  let m : Fin k→ℕ := fun i => 2+if i=i0 then n-a-2*k else 0
  refine ⟨m,?_,?_⟩
  · have hs : (∑i : Fin k,if i=i0 then n-a-2*k else 0)=n-a-2*k := by simp
    have he : (∑i,m i)=2*k+(n-a-2*k) := by
      dsimp only [m]
      rw [Finset.sum_add_distrib,hs]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
      omega
    omega
  · intro i
    dsimp only [m]
    omega

/-- The SAME original slot pattern and root cusp count, preserving all
slot labels. The first occurring spherical allocation fixes its genuine
singleton blocks; no arbitrary planar-pattern field is added. -/
theorem exists_spherical_allocation_of_large_cusps {k n0 a : ℕ}
    (p : SlotPattern k) (E0 : ExteriorAllocation p 0 n0 0 a)
    (n : ℕ) (hn : a+2*k≤n) : Nonempty (ExteriorAllocation p 0 n 0 a) := by
  have hk := spherical_slot_count_pos p
  obtain ⟨m,hm,hstable⟩ := exists_stable_cap_cusp_vector k a n hk hn
  let e := slotBlockEquiv p E0
  let q : Block p→ℕ := fun b => m (e.symm b)
  have hq : (∑b,q b)+a=n := by
    have hs := e.symm.sum_comp m
    change (∑b,m (e.symm b)) + a=n
    rw [hs]
    exact hm
  refine ⟨⟨(fun _ => 0,q),hq,?_,?_⟩⟩
  · have hr := spherical_euler_rigidity p E0.val.1 E0.val.2 E0.property
    simp only [Nat.cast_zero,Finset.sum_const_zero,hr.2.1,hr.2.2.1]
    omega
  · intro b
    have hb := spherical_block_card_one p E0.val.1 E0.val.2 E0.property b
    have hs := hstable (e.symm b)
    change 1≤2*(0:ℤ)+(q b:ℤ)+b.val.card-2
    dsimp only [q]
    omega

end WP.V5.Stage1.SphereLimit
