import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakSplit

/-! Passing an additive integral identity from open patches to any compact test. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


theorem Test.mono {U V : Set E} {χ : E → ℝ} (h : Test χ U) (hs : U ⊆ V) :
    Test χ V := ⟨h.1, h.2.1, h.2.2.trans hs⟩

theorem cover_test {D : Set E} {χ : E → ℝ} (hχ : Test χ D)
    (P : (E → ℝ) → Prop) (h₀ : P 0)
    (ha : ∀ f g, Test f D → Test g D → P f → P g → P (f + g))
    (hl : ∀ x ∈ D, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ ∀ f, Test f U → P f) :
    P χ := by
  have hk : IsCompact (tsupport χ) := hχ.2.1
  let B (K : Set E) := ∃ U, IsOpen U ∧ K ⊆ U ∧ U ⊆ D ∧ ∀ f, Test f U → P f
  suffices h : B (tsupport χ) by
    obtain ⟨U, _, hu, _, hh⟩ := h
    exact hh χ ⟨hχ.1, hχ.2.1, hu⟩
  apply hk.induction_on (p := B)
  · refine ⟨∅, isOpen_empty, le_rfl, empty_subset _, fun f hf => ?_⟩
    have he : f = 0 := by
      funext x
      by_contra hn
      exact hf.2.2 (subset_tsupport _ hn)
    exact he.symm ▸ h₀
  · rintro s t hs ⟨U, hu, ht, hd, hp⟩
    exact ⟨U, hu, hs.trans ht, hd, hp⟩
  · rintro s t ⟨U, hu, hs, hd, hp⟩ ⟨V, hv, ht, he, hq⟩
    refine ⟨U ∪ V, hu.union hv, union_subset_union hs ht, union_subset hd he, fun f hf => ?_⟩
    obtain ⟨a, b, h₁, h₂, rfl⟩ := split_test hu hv hf
    exact ha a b (h₁.mono hd) (h₂.mono he) (hp a h₁) (hq b h₂)
  intro x hx
  obtain ⟨U, hu, hx', hd, hp⟩ := hl x (hχ.2.2 hx)
  exact ⟨U, mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hx'), U, hu, le_rfl, hd, hp⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
