import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Choose

/-! A finite-kernel lift is the solution of its compatible finite multiplication equations. The
finite discrete choices over each element are compact in the product
topology. Each multiplication equation defines a closed constraint. -/

noncomputable section

open Set

namespace WP.V5.Stage1.CoherentLift

variable {D E G : Type*} [Group D] [Group E] [Group G]

/-- Finite batches of multiplication equations suffice to construct the
whole lift across a surjection with finite kernel. -/
theorem exists_lift_of_finite_mul_equations (q : E →* G) [Finite q.ker]
    (hq : Function.Surjective q) (p : D →* G)
    (hLocal : ∀ F : Finset D, ∃ f : D → E, (∀ a, q (f a) = p a) ∧
      ∀ a ∈ F, ∀ b ∈ F, f (a * b) = f a * f b) : ∃ σ : D →* E, q.comp σ = p := by
  classical
  choose representative hRepresentative using fun a : D => hq (p a)
  let : TopologicalSpace E := ⊥
  let : DiscreteTopology E := ⟨rfl⟩
  let : TopologicalSpace q.ker := ⊥
  let : DiscreteTopology q.ker := ⟨rfl⟩
  let value : (D → q.ker) → D → E := fun s a => representative a * (s a : E)
  have hContinuous (a : D) : Continuous fun s : D → q.ker => value s a := by
    have h : Continuous (fun k : q.ker => representative a * (k : E)) :=
      continuous_of_discreteTopology
    exact h.comp (continuous_apply a)
  let good : Finset D → Set (D → q.ker) := fun F =>
    {s | ∀ a ∈ F, ∀ b ∈ F, value s (a * b) = value s a * value s b}
  have hClosed (F : Finset D) : IsClosed (good F) := by
    have heq : good F =
        ⋂ (a : D) (_ : a ∈ F) (b : D) (_ : b ∈ F),
          {s : D → q.ker | value s (a * b) = value s a * value s b} := by
      ext s
      simp [good]
    rw [heq]
    exact isClosed_iInter fun a => isClosed_iInter fun _ =>
      isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (hContinuous (a * b)) ((hContinuous a).mul (hContinuous b))
  have hDirected : Directed (· ⊇ ·) good := by
    intro F J
    refine ⟨F ∪ J, ?_, ?_⟩
    · intro s hs a ha b hb
      exact hs a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)
    · intro s hs a ha b hb
      exact hs a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)
  have hNonempty (F : Finset D) : (good F).Nonempty := by
    obtain ⟨f, hProj, hMul⟩ := hLocal F
    let s : D → q.ker := fun a => ⟨(representative a)⁻¹ * f a, by
      change q ((representative a)⁻¹ * f a) = 1
      rw [map_mul, map_inv, hRepresentative, hProj, inv_mul_cancel]⟩
    have hValue (a : D) : value s a = f a := mul_inv_cancel_left _ _
    refine ⟨s, fun a ha b hb => ?_⟩
    rw [hValue, hValue, hValue]
    exact hMul a ha b hb
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    good hDirected hNonempty (fun F => (hClosed F).isCompact) hClosed
  have hMul (a b : D) : value s (a * b) = value s a * value s b :=
    (Set.mem_iInter.mp hs {a, b}) a (by simp) b (by simp)
  have hOne : value s 1 = 1 := by
    have h := hMul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  refine ⟨{ toFun := value s, map_one' := hOne, map_mul' := hMul }, ?_⟩
  ext a
  change q (representative a * (s a : E)) = p a
  rw [map_mul, hRepresentative, MonoidHom.mem_ker.mp (s a).property, mul_one]

end WP.V5.Stage1.CoherentLift
