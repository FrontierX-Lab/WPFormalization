import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Uniform comparison of two small-parameter filters on compact chart supports. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n} {L : Fin n → ℝ}

theorem compact_small {X : Type} [TopologicalSpace X] {S K : Set X} (hK : IsCompact K)
    (f g : X → ℝ) {a : ℝ}
    (h : ∀ x ∈ K, (∀ᶠ y in 𝓝[S] x, g y < a) ∨
      ∃ r > 0, ∀ᶠ y in 𝓝[S] x, r ≤ f y) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ K, y ∈ S → f y < ε → g y < a := by
  apply hK.induction_on
    (p := fun T => ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ T, y ∈ S → f y < ε → g y < a)
  · simp
  · exact fun _ _ hst ht => ht.mono fun r hr y hy => hr y (hst hy)
  · intro s t hs ht
    filter_upwards [hs, ht] with ε he he' y hy
    exact hy.elim (he y) (he' y)
  · intro x hx
    rcases h x hx with ha | ⟨r, hr, hh⟩
    · exact ⟨{y | y ∈ S → g y < a},
        mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp ha),
        Eventually.of_forall fun _ _ hy hs _ => hy hs⟩
    refine ⟨{y | y ∈ S → r ≤ f y},
      mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp hh), ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with ε he y hy hs hf
    exact False.elim (not_lt_of_ge (hy hs) (hf.trans he))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
