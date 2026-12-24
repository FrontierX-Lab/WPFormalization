import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageBoundBranch

/-! A uniform bound on a neighbourhood of a compact slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}

namespace Passage

theorem compact_bound {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) {x : Y} (H : ℝ → X → Y → Prop)
    (hm : ∀ {c c' : ℝ} {u : X} {y : Y}, H c u y → c ≤ c' → H c' u y)
    (h : ∀ u ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ᶠ z : X × Y in 𝓝 (u, x), H c z.1 z.2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, ∀ u ∈ K, ∀ᶠ v in 𝓝 u, H c v y := by
  classical
  let O := fun c : ℝ => interior {z : X × Y | H c z.1 z.2}
  have h₁ : K ×ˢ ({x} : Set Y) ⊆ ⋃ c, O c := by
    rintro ⟨u, y⟩ ⟨hu, hy⟩
    change y = x at hy
    subst y
    obtain ⟨c, _, hc⟩ := h u hu
    exact Set.mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr hc⟩
  obtain ⟨s, hs⟩ := (hK.prod isCompact_singleton).elim_finite_subcover O
    (fun _ => isOpen_interior) h₁
  obtain ⟨b, hb⟩ := s.finite_toSet.bddAbove
  have h₂ : K ×ˢ ({x} : Set Y) ⊆ O (max 1 b) := by
    intro p hp
    obtain ⟨c, hc, h₃⟩ := Set.mem_iUnion₂.mp (hs hp)
    exact interior_mono (s := {z : X × Y | H c z.1 z.2})
      (fun _ hz => hm hz ((hb hc).trans (le_max_right _ _))) h₃
  obtain ⟨U, T, hU, hT, h₃, h₄, h₅⟩ :=
    generalized_tube_lemma hK isCompact_singleton isOpen_interior h₂
  refine ⟨max 1 b, lt_max_of_lt_left zero_lt_one, ?_⟩
  filter_upwards [hT.eventually_mem (h₄ (Set.mem_singleton x))] with y hy u hu
  filter_upwards [hU.eventually_mem (h₃ hu)] with v hv
  have hg := interior_subset (h₅ (a := (v, y)) ⟨hv, hy⟩)
  exact hg

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
