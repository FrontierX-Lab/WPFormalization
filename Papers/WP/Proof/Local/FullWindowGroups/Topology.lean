import Papers.WP.Proof.Local.FullWindowGroups.Group
import Mathlib.Topology.Algebra.Group.Basic

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial

theorem continuous_actual_displacement : Continuous displacement := by
  change Continuous (fun a : PSL2 => dist UpperHalfPlane.I (a • UpperHalfPlane.I))
  fun_prop

@[simp] theorem actual_displacement_one : displacement (1 : PSL2) = 0 := by
  change dist UpperHalfPlane.I ((1 : PSL2) • UpperHalfPlane.I) = 0
  simp

theorem reconstructed_carrier_closed (W : WindowSequence) (h : FiniteWindowRelations W) :
    IsClosed (reconstructedSubgroup W h : Set PSL2) := by
  have he : (reconstructedSubgroup W h : Set PSL2)ᶜ =
      ⋃ n : ℕ, {a : PSL2 | displacement a < (n : ℝ)} \ ((W n).atoms : Set PSL2) := by
    ext a
    constructor
    · intro ha
      obtain ⟨n,hn⟩ := exists_nat_gt (displacement a)
      apply mem_iUnion.mpr
      exact ⟨n,hn,fun hw => ha ⟨n,hw⟩⟩
    · intro ha
      obtain ⟨n,hn,hnot⟩ := mem_iUnion.mp ha
      intro hc
      exact hnot ((carrier_cutoff_iff h n a).mp ⟨hc,le_of_lt hn⟩)
  rw [←isOpen_compl_iff,he]
  apply isOpen_iUnion
  intro n
  exact (isOpen_lt continuous_actual_displacement continuous_const).sdiff
    (Finset.finite_toSet _).isClosed

theorem reconstructed_discrete (W : WindowSequence) (h : FiniteWindowRelations W) :
    DiscreteTopology (reconstructedSubgroup W h) := by
  classical
  let U : Set PSL2 := {a | displacement a < 1} \ (((W 1).atoms.erase 1 : Finset PSL2) : Set PSL2)
  have hU : IsOpen U := (isOpen_lt continuous_actual_displacement continuous_const).sdiff
    (Finset.finite_toSet _).isClosed
  have he : (Subtype.val : reconstructedSubgroup W h → PSL2) ⁻¹' U = {1} := by
    ext a
    constructor
    · rintro ⟨hd,hn⟩
      have hd' : displacement a.val < (1 : ℝ) := hd
      have hw : a.val ∈ (W 1).atoms :=
        (carrier_cutoff_iff h 1 a.val).mp ⟨a.property,by simpa using (le_of_lt hd')⟩
      have ha : a.val = 1 := by
        by_contra hne
        exact hn (Finset.mem_erase.mpr ⟨hne,hw⟩)
      simpa only [mem_singleton_iff] using (Subtype.ext ha : a = 1)
    · rintro rfl
      change displacement (1 : PSL2) < 1 ∧ (1 : PSL2) ∉ (W 1).atoms.erase 1
      simp
  apply discreteTopology_of_isOpen_singleton_one
  rw [←he]
  exact hU.preimage continuous_subtype_val

def reconstructedState (W : WindowSequence) (h : FiniteWindowRelations W) : SubgroupState :=
  ⟨{toSubgroup := reconstructedSubgroup W h,isClosed' := reconstructed_carrier_closed W h}⟩

def reconstructedSurfaceGroup (W : WindowSequence) (h : FiniteWindowRelations W) : SurfaceGroup :=
  ⟨reconstructedState W h, reconstructed_discrete W h, reconstructed_torsionFree W h⟩

@[simp] theorem surfaceGroup_mem (W : WindowSequence) (h : FiniteWindowRelations W) (a : PSL2) :
    a ∈ (reconstructedSurfaceGroup W h).val.group ↔ ∃ n, a ∈ (W n).atoms := Iff.rfl

theorem surfaceGroup_window_eq (W : WindowSequence) (h : FiniteWindowRelations W) (n : ℕ) :
    ((reconstructedSurfaceGroup W h).val.group : Set PSL2) ∩ window (n : ℝ) = (W n).atoms :=
  reconstructed_window_eq W h n

end WP.V5.Local.WindowGroup
