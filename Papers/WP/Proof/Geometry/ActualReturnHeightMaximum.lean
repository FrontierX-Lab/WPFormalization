import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! A local finiteness criterion for the identity of the maximum of a
family of continuous return heights. It suffices that finitely many
curves enter each compact window above a positive cutoff. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set

/-- If the positive maximum is unique and a given height attains it,
that height still attains it everywhere on the same interval of positivity. -/
theorem maximum_identity_on_interval {ι : Type*} (f : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i))
    (hfinite : ∀ S : Set ℝ, IsCompact S → ∀ ε : ℝ, 0 < ε →
      {i | ∃ x ∈ S, ε ≤ f i x}.Finite)
    (hex : ∀ x, (∃ i, 0 < f i x) → ∃! i, ∀ j, f j x ≤ f i x)
    (i : ι) {x y : ℝ} (hmax : ∀ j, f j x ≤ f i x)
    (hpos : ∀ t ∈ uIcc x y, 0 < f i t) : ∀ j, f j y ≤ f i y := by
  classical
  let S := uIcc x y
  have hx : x ∈ S := left_mem_uIcc
  have hy : y ∈ S := right_mem_uIcc
  have hS : IsCompact S := isCompact_uIcc
  obtain ⟨u, hu, hm⟩ := hS.exists_isMinOn ⟨x, hx⟩ (hf i).continuousOn
  let C := {k | ∃ t ∈ S, f i u ≤ f k t}
  have hc : C.Finite := hfinite S hS _ (hpos u hu)
  let M (k : ι) := {t | ∀ j, f j t ≤ f k t}
  have hclosed (k : ι) : IsClosed (M k) := by
    rw [show M k = ⋂ j, {t | f j t ≤ f k t} by ext; simp [M]]
    exact isClosed_iInter fun j => isClosed_le (hf j) (hf k)
  let B := ⋃ k ∈ C \ {i}, M k
  have hB : IsClosed B := hc.sdiff.isClosed_biUnion (fun k _ => hclosed k)
  have huB (t : ℝ) (ht : t ∈ S) (h : t ∉ M i) : t ∈ B := by
    obtain ⟨k, hk, _⟩ := hex t ⟨i, hpos t ht⟩
    have hne : k ≠ i := by rintro rfl; exact h hk
    exact mem_iUnion₂.mpr ⟨k, ⟨⟨t, ht, (hm ht).trans (hk i)⟩, hne⟩, hk⟩
  by_contra h
  have hcover : S ⊆ M i ∪ B := fun t ht => or_iff_not_imp_left.mpr (huB t ht)
  obtain ⟨t, ht, hi, htB⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected S from isPreconnected_uIcc) (M i) B (hclosed i) hB hcover
    ⟨x, hx, hmax⟩ ⟨y, hy, huB y hy h⟩
  obtain ⟨k, hk, htk⟩ := mem_iUnion₂.mp htB
  exact hk.2 ((hex t ⟨i, hpos t ht⟩).unique htk hi)

end WP.Geometry.HyperbolicGaps
