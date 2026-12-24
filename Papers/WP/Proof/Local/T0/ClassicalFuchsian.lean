import Papers.WP.Proof.Local.T0.PSLActionGeometry
import Papers.WP.Proof.Local.T0.PSLDisplacementGrowth
import Papers.WP.Proof.Local.T0.PSLCyclicCentralizer
import Papers.WP.Proof.Local.T0.PSLMargulis
import Mathlib

/-! The original classical Fuchsian estimates for the actual PSL action.
The statements and normalization are recorded in EXTERNAL_ASSUMPTIONS.md. -/
noncomputable section
open scoped UpperHalfPlane

namespace WP.V5.ClassicalFuchsian
open WP.V5.RootedHolonomy

/-- Classical 2D Margulis lemma: one positive constant, uniform in every free
discrete PSL subgroup, every point and both small movers. Martelli Ch4 §2.3–2.4. -/
theorem exists_margulis_commute :
    ∃ μ : ℝ, 0 < μ ∧ ∀ Γ : Subgroup G, ∀ [DiscreteTopology Γ] [IsCancelSMul Γ ℍ],
      ∀ a ∈ Γ, ∀ b ∈ Γ, ∀ z : ℍ,
        dist z (a • z) < 2 * μ → dist z (b • z) < 2 * μ → Commute a b := by
  refine ⟨1/4, by norm_num, ?_⟩
  intro Γ _ _ a ha b hb z hda hdb
  have hc : (2 : ℝ)*(1/4) = 1/2 := by norm_num
  rw [hc] at hda hdb
  exact commute_of_small_psl_displacement Γ a b ha hb z hda hdb

/-- The entire centralizer of a nonidentity element in a free discrete
Fuchsian group is infinite cyclic, with its generator IN that original group.
Series §4.1, Lemmas 4.14–4.15 / Prop4.16; Martelli Ch4 Lemmas 2.1–2.2. -/
theorem exists_cyclic_centralizer (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a : G) (ha : a ∈ Γ) (hne : a ≠ 1) :
    ∃ c : G, c ∈ Γ ∧ ¬IsOfFinOrder c ∧
      ∀ b ∈ Γ, Commute a b ↔ b ∈ Subgroup.zpowers c := by
  exact WP.V5.RootedHolonomy.PositiveFrame.exists_cyclic_centralizer Γ a ha hne

/-- Classical self-normalizing commuting class. Hyperbolic axis reversal has
an interior fixed point; parabolic dilation contradicts discreteness.
Series Lemma4.15 / Prop4.17 and Martelli Ch4 Lemma2.2. -/
theorem commute_of_commute_conjugate (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a b : G) (ha : a ∈ Γ) (hne : a ≠ 1) (hb : b ∈ Γ)
    (hcomm : Commute a (b * a * b⁻¹)) : Commute a b := by
  exact WP.V5.RootedHolonomy.PositiveFrame.commute_of_commute_conjugate Γ a b ha hne hb hcomm

/-- Classical displacement propagation for a hyperbolic or parabolic
isometry. The Poincare metric has curvature -1 and no factor is rescaled.
Series §3.2.1–3.2.2 (hyperbolic formula on printed p53), §2.1 distance formula. -/
theorem sinh_displacement_le (Γ : Subgroup G)
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (a : G) (ha : a ∈ Γ) (hne : a ≠ 1) (x y : ℍ) :
    Real.sinh (dist y (a • y) / 2) ≤
      Real.exp (dist x y) * Real.sinh (dist x (a • x) / 2) :=
  sinh_half_displacement_growth Γ a ha hne x y

end WP.V5.ClassicalFuchsian
