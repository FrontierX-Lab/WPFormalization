import Papers.WP.Proof.Local.UniformPrimitive.ThinWindow
import Papers.WP.Proof.Local.T0.ThickPrimitiveWindowBound
import Papers.WP.Proof.Local.T0.CyclicPrimitiveWindowBound

/-! Original uniform proof: choose the ordinary Margulis constant only IN
THE PROOF, fix the numerical thin scale and compact net before varying Gamma,
and prove the two branches on its actual primitive window. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane
namespace WP.V5.Local.UniformPrimitiveProof
open WP.V5.RootedHolonomy WP.V5.ClassicalFuchsian

/-- The paper's new UNIFORM primitive bound, for every free discrete actual
PSL subgroup, including both orientations and parabolics, without finite area. -/
theorem uniform_primitiveWindow_bound (R : ℝ) :
    ∃ M : ℕ, ∀ Γ : Subgroup G, ∀ [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
      (primitiveWindow Γ R).Finite ∧ (primitiveWindow Γ R).ncard ≤ M := by
  classical
  obtain ⟨mu, hmu, hMarg⟩ := exists_margulis_commute
  obtain ⟨M, hM⟩ := thick_primitiveWindow_uniform_bound R (thinScale mu R)
    (thinScale_pos mu hmu R)
  refine ⟨max M 2, ?_⟩
  intro Γ _ _
  by_cases hthick : ∀ a ∈ Γ, a ≠ 1 →
      2 * thinScale mu R ≤ dist UpperHalfPlane.I (a • UpperHalfPlane.I)
  · obtain ⟨hfin, hbound⟩ := hM Γ hthick
    exact ⟨hfin, hbound.trans (le_max_left _ _)⟩
  · push Not at hthick
    obtain ⟨a, ha, hne, hsmall⟩ := hthick
    obtain ⟨c, hc, hcyclic⟩ := thin_window_cyclic mu hmu Γ
      (fun x hx y hy hdx hdy => hMarg Γ x hx y hy UpperHalfPlane.I hdx hdy)
      R a ha hne hsmall
    obtain ⟨hfin, hbound⟩ := primitiveWindow_card_le_two_of_cyclic Γ R c hc
      (fun b hb => hcyclic b hb.1.1 hb.2)
    exact ⟨hfin, hbound.trans (le_max_right _ _)⟩


end WP.V5.Local.UniformPrimitiveProof
