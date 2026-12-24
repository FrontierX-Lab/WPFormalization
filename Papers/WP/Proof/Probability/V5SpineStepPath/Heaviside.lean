import Papers.WP.Proof.Probability.V5SpineClassicalProposal.J1Carrier

/-! Real-threshold right-continuous steps on the ORIGINAL closed Time.
The last point is allowed to jump; no left-continuity at1 is imposed. -/
noncomputable section
open Set Filter
open scoped Topology
namespace WP.Probability.SpineStepPath
open SpineClassicalProposal

def heaviside (r c : ℝ) (t : Time) : ℝ := if r  ≤  t.val then c else 0

lemma heaviside_cadlag (r c : ℝ) : IsCadlag (heaviside r c) := by
  constructor
  · intro x
    change Tendsto (heaviside r c) (𝓝[>] x) (𝓝 (heaviside r c x))
    by_cases hx : r  ≤  x.val
    · rw [show heaviside r c x=c from ite_eq_left hx]
      have he : ∀ᶠ y : Time in 𝓝[>] x, heaviside r c y=c := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact ite_eq_left (hx.trans (le_of_lt hy))
      exact tendsto_const_nhds.congr' (he.mono (fun _ hy => hy.symm))
    · rw [show heaviside r c x=0 from ite_eq_right hx]
      have hn : ∀ᶠ y : Time in 𝓝 x, y.val  <  r :=
        (continuous_subtype_val.tendsto x).eventually (gt_mem_nhds (lt_of_not_ge hx))
      have he : ∀ᶠ y : Time in 𝓝[>] x, heaviside r c y=0 := by
        filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with y hy
        exact ite_eq_right (not_le.mpr hy)
      exact tendsto_const_nhds.congr' (he.mono (fun _ hy => hy.symm))
  · intro x
    by_cases hx : x.val  ≤  r
    · refine ⟨0,?_⟩
      have he : ∀ᶠ y : Time in 𝓝[<] x, heaviside r c y=0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact ite_eq_right (not_le.mpr (lt_of_lt_of_le hy hx))
      exact tendsto_const_nhds.congr' (he.mono (fun _ hy => hy.symm))
    · refine ⟨c,?_⟩
      have hn : ∀ᶠ y : Time in 𝓝 x, r  <  y.val :=
        (continuous_subtype_val.tendsto x).eventually (lt_mem_nhds (lt_of_not_ge hx))
      have he : ∀ᶠ y : Time in 𝓝[<] x, heaviside r c y=c := by
        filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with y hy
        exact ite_eq_left (le_of_lt hy)
      exact tendsto_const_nhds.congr' (he.mono (fun _ hy => hy.symm))

end WP.Probability.SpineStepPath
