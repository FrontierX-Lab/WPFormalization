import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBranchCompact

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
structure PeriodicChart (X Z : Type) [TopologicalSpace X] [TopologicalSpace Z] where
  support : Set X
  display : X → Z
  tag : X → X
  compact : IsCompact support
  regular : ∀ x ∈ support, ContinuousAt display x
  isolated : ∀ x ∈ support, ∀ᶠ z in 𝓝 x, display z = display x → z = x
  closed : IsClosed {p : X × X | tag p.1 = tag p.2}
  fixed : ∀ x, tag (tag x) = tag x
  represented : ∀ x ∈ support, tag x ∈ support ∧ display (tag x) = display x

namespace PeriodicChart
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
variable (P : PeriodicChart X Z)

def fiber (y : Z) := {x | x ∈ P.support ∧ P.display x = y ∧ P.tag x = x}

theorem finite (y : Z) : (P.fiber y).Finite :=
  (compact_branches P.compact P.regular y (fun x hx he => by
    rw [← he]; exact P.isolated x hx)).subset fun _ hx => ⟨hx.1, hx.2.1⟩

def indices (y : Z) := (P.finite y).toFinset

theorem mem_indices (y : Z) (x : X) :
    x ∈ P.indices y ↔ x ∈ P.support ∧ P.display x = y ∧ P.tag x = x :=
  Set.Finite.mem_toFinset _

theorem tag_mem (x : X) (hx : x ∈ P.support) : P.tag x ∈ P.indices (P.display x) :=
  (P.mem_indices _ _).mpr ⟨(P.represented x hx).1, (P.represented x hx).2, P.fixed x⟩

def trace {M : Type} [AddCommMonoid M] (v : X → M) (y : Z) := ∑ x ∈ P.indices y, v x

structure Sections (y : Z) where
  lift : X → Z → X
  base : ∀ x ∈ P.indices y, lift x y = x
  regular : ∀ x ∈ P.indices y, ContinuousAt (lift x) y
  returnTag : ∀ x ∈ P.support, P.display x = y →
    ∀ᶠ z in 𝓝 x, P.tag (lift (P.tag x) (P.display z)) = P.tag z

theorem sections_near (y : Z) (s : P.Sections y) :
    ∀ᶠ z in 𝓝 y,
      Set.InjOn (fun x => P.tag (s.lift x z)) ↑(P.indices y) ∧
      ↑(P.indices z) ⊆ (fun x => P.tag (s.lift x z)) '' ↑(P.indices y) := by
  have hi : ∀ᶠ z in 𝓝 y, ∀ x ∈ P.indices y, ∀ u ∈ P.indices y, x ≠ u →
      P.tag (s.lift x z) ≠ P.tag (s.lift u z) := by
    apply (eventually_all_finset _).mpr
    intro x hx
    apply (eventually_all_finset _).mpr
    intro u hu
    by_cases h : x = u
    · exact Eventually.of_forall fun _ he => (he h).elim
    have h₀ : P.tag (s.lift x y) ≠ P.tag (s.lift u y) := by
      rw [s.base _ hx, s.base _ hu, ((P.mem_indices y _).mp hx).2.2,
        ((P.mem_indices y _).mp hu).2.2]
      exact h
    have hc := (s.regular x hx).prodMk_nhds (s.regular u hu)
    exact (hc.eventually (P.closed.isOpen_compl.eventually_mem
      (x := (s.lift x y, s.lift u y)) h₀)).mono fun _ hz _ => hz
  have hn := compact_near_branches P.compact P.regular y
    (fun w => ∃ a ∈ P.indices y, P.tag (s.lift a (P.display w)) = P.tag w)
    (fun x hx he => (s.returnTag _ hx he).mono fun _ hz =>
      ⟨P.tag x, he ▸ P.tag_mem x hx, hz⟩)
  filter_upwards [hi, hn] with z hi' hn'
  refine ⟨fun x hx u hu he => not_ne_iff.mp fun h => hi' x hx u hu h he, ?_⟩
  intro x hx
  obtain ⟨hx₀, hx₁, hx₂⟩ := (P.mem_indices z x).mp hx
  obtain ⟨a, ha, h⟩ := hn' x hx₀ hx₁
  rw [hx₁, hx₂] at h
  exact ⟨a, ha, h⟩

end PeriodicChart

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
