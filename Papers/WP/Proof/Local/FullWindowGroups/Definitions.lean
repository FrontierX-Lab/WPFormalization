import Papers.WP.Proof.Local.Representation.Chabauty
import Papers.WP.Proof.Local.V5FiniteFactorialDefinitions

/-! Full matrix windows, not primitive windows. The assumptions below are
finite-level support/restriction and word predicates. No group, closedness,
discreteness, probability law or statistical conclusion is an input field. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

abbrev WindowSequence := ℕ → Configuration PSL2

structure FiniteWindowRelations (W : WindowSequence) : Prop where
  restriction : ∀ n m : ℕ, n ≤ m → ∀ a : PSL2,
    a ∈ (W n).atoms ↔ a ∈ (W m).atoms ∧ displacement a ≤ (n : ℝ)
  one : (1 : PSL2) ∈ (W 0).atoms
  inv : ∀ n (a : PSL2), a ∈ (W n).atoms → a⁻¹ ∈ (W n).atoms
  mul : ∀ n (a b : PSL2), a ∈ (W n).atoms → b ∈ (W n).atoms →
    a*b ∈ (W (2*n)).atoms
  noTorsion : ∀ n (a : PSL2), a ∈ (W n).atoms → ∀ m : ℕ,
    0 < m → a^m=1 → a=1

def windowCarrier (W : WindowSequence) : Set PSL2 := {a | ∃ n, a ∈ (W n).atoms}

theorem mem_mono {W : WindowSequence} (h : FiniteWindowRelations W)
    {n m : ℕ} (hnm : n ≤ m) {a : PSL2} (ha : a ∈ (W n).atoms) :
    a ∈ (W m).atoms := ((h.restriction n m hnm a).mp ha).1

theorem mem_displacement_le {W : WindowSequence} (h : FiniteWindowRelations W)
    {n : ℕ} {a : PSL2} (ha : a ∈ (W n).atoms) : displacement a ≤ (n : ℝ) :=
  ((h.restriction n n le_rfl a).mp ha).2

theorem carrier_cutoff_iff {W : WindowSequence} (h : FiniteWindowRelations W)
    (n : ℕ) (a : PSL2) :
    (a ∈ windowCarrier W ∧ displacement a ≤ (n : ℝ)) ↔ a ∈ (W n).atoms := by
  constructor
  · rintro ⟨⟨m,hm⟩,hd⟩
    exact (h.restriction n (max n m) (le_max_left n m) a).mpr
      ⟨mem_mono h (le_max_right n m) hm,hd⟩
  · intro ha
    exact ⟨⟨n,ha⟩,mem_displacement_le h ha⟩

end WP.V5.Local.WindowGroup
