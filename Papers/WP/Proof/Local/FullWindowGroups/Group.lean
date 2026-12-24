import Papers.WP.Proof.Local.FullWindowGroups.Definitions

noncomputable section
set_option autoImplicit false
open Set
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

def reconstructedSubgroup (W : WindowSequence) (h : FiniteWindowRelations W) : Subgroup PSL2 where
  carrier := windowCarrier W
  one_mem' := ⟨0,h.one⟩
  inv_mem' := by
    rintro a ⟨n,hn⟩
    exact ⟨n,h.inv n a hn⟩
  mul_mem' := by
    rintro a b ⟨n,hn⟩ ⟨m,hm⟩
    exact ⟨2*(max n m),h.mul (max n m) a b
      (mem_mono h (le_max_left n m) hn) (mem_mono h (le_max_right n m) hm)⟩

@[simp] theorem reconstructed_mem (W : WindowSequence) (h : FiniteWindowRelations W)
    (a : PSL2) : a ∈ reconstructedSubgroup W h ↔ ∃ n, a ∈ (W n).atoms := Iff.rfl

theorem reconstructed_torsionFree (W : WindowSequence) (h : FiniteWindowRelations W) :
    TorsionFree (reconstructedSubgroup W h) := by
  rintro a m hm hp
  obtain ⟨n,hn⟩ := a.property
  apply Subtype.ext
  apply h.noTorsion n a.val hn m hm
  simpa only [Subgroup.coe_pow,Subgroup.coe_one] using
    congrArg (fun b : reconstructedSubgroup W h => (b : PSL2)) hp

theorem reconstructed_window_eq (W : WindowSequence) (h : FiniteWindowRelations W) (n : ℕ) :
    (reconstructedSubgroup W h : Set PSL2) ∩ window (n : ℝ) = (W n).atoms := by
  ext a
  exact carrier_cutoff_iff h n a

end WP.V5.Local.WindowGroup
