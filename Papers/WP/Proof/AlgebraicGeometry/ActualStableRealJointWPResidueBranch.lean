import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResidueCover

/-! Two lifts of the same fibre germ differ by one deck transformation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Lift

variable {G : Type} [Group G] {D : Set ℂ}
    {δ : G → ℂ → ℂ} {p : ℂ → ℂ} {J : G → ℂ → ℝ}

variable {M : Type} {π : ℂ → M} {v : ℂ → M} {z : ℂ} {a b : ℂ → ℂ}

def Branch (D : Set ℂ) (π : ℂ → M) (v : ℂ → M) (a : ℂ → ℂ) (z : ℂ) : Prop :=
  AnalyticAt ℂ a z ∧ a z ∈ D ∧ π ∘ a =ᶠ[𝓝 z] v

theorem Branch.near (ha : Branch D π v a z) (ho : IsOpen D) :
    ∀ᶠ w in 𝓝 z, Branch D π v a w :=
  ha.1.eventually_analyticAt.and ((ha.1.continuousAt.eventually
    (ho.eventually_mem ha.2.1)).and ha.2.2.eventuallyEq_nhds)

theorem Sheets.branch_change (h : Sheets D δ p)
    (hπ : ∀ y w, π y = π w → p y = p w)
    (ha : Branch D π v a z) (hb : Branch D π v b z) :
    ∃ g, b =ᶠ[𝓝 z] δ g ∘ a := by
  have he : (p ∘ b) =ᶠ[𝓝 z] p ∘ a :=
    (hb.2.2.trans ha.2.2.symm).mono fun _ hw => hπ _ _ hw
  obtain ⟨g, hg⟩ := (h.via _ hb.2.1 _ ha.2.1).mp he.self_of_nhds
  have ht := (h.smooth g _ ha.2.1).continuousAt.comp ha.1.continuousAt
  have hi : ∃ s ∈ 𝓝 (b z), InjOn p s := by
    obtain ⟨hr, hn⟩ := h.regular _ hb.2.1
    have H := hr.hasStrictDerivAt.hasStrictFDerivAt_equiv hn
    exact ⟨_, (H.toOpenPartialHomeomorph p).open_source.mem_nhds
      H.mem_toOpenPartialHomeomorph_source, (H.toOpenPartialHomeomorph p).injOn⟩
  obtain ⟨s, hs, hs'⟩ := hi
  have hs₁ : s ∈ 𝓝 ((δ g ∘ a) z) := by rwa [← show b z = (δ g ∘ a) z from hg]
  refine ⟨g, ?_⟩
  filter_upwards [he, hb.1.continuousAt.eventually hs, ht.eventually hs₁,
    ha.near h.openSet] with y hy hm hn ha'
  exact hs' hm hn (hy.trans (h.proj g ha'.2.1).symm)

end Lift
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
