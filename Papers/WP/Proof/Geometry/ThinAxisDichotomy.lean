import Papers.WP.Proof.Geometry.ConnectedThinCurve
import Papers.WP.Proof.Geometry.ParabolicNormalizer
import Papers.WP.Proof.Geometry.ShortPrimitiveAxis

noncomputable section
open scoped MatrixGroups UpperHalfPlane Topology
open Set Filter
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicThin
open HyperbolicMargulis HyperbolicModel HyperbolicModel.Axial Classification AxisClassification
open PrimitiveRoots PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual primitive closed axis is either shorter than the ORIGINAL
half-unit threshold or contains a point with every nontrivial deck
 displacement at least one half. No finite area or compactness is needed. -/
theorem short_or_thick_axis (γ : Γ) (a : ℝ → ℍ) (ha : Isometry a)
    (P : ℝ) (hP : 0 < P)
    (htrans : ∀ t, (γ : SL(2, ℝ)) • a t=a (t+P))
    (hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ) :
    P < 1/2 ∨ ∃ t : ℝ, ∀ δ : Γ, δ ≠ 1 → (1/2 : ℝ) ≤ dist (a t) ((δ : SL(2, ℝ)) • a t) := by
  by_cases hthick : ∃ t : ℝ, ∀ δ : Γ, δ ≠ 1 → (1/2 : ℝ) ≤ dist (a t) ((δ : SL(2, ℝ)) • a t)
  · exact Or.inr hthick
  left
  have hthin (t : ℝ) : ∃ δ : Γ, δ ≠ 1 ∧ dist (a t) ((δ : SL(2, ℝ)) • a t) < 1/2 := by
    by_contra h
    apply hthick
    refine ⟨t, ?_⟩
    intro δ hδ
    by_contra hh
    exact h ⟨δ,hδ,lt_of_not_ge hh⟩
  obtain ⟨δ,hδ,hsmall⟩ := hthin 0
  let F : C(ℝ, ℍ) := ⟨a,ha.continuous⟩
  have hperiod (t : ℝ) : F (t+P)=(γ : SL(2, ℝ)) • F t := (htrans t).symm
  have hcc := commute_with_period_conjugate_of_thin_curve Γ F γ P hperiod hthin δ hδ hsmall
  have hhyper := hyperbolic_of_positive_axis γ a ha P hP htrans
  have hc := commute_of_commute_conjugate_period Γ γ δ hhyper hδ hcc
  obtain ⟨n,hn⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ hhyper hp 1
    (by norm_num) (by simp) δ).mp hc.symm
  have hn0 : n ≠ 0 := by intro h; apply hδ; simpa [h] using hn
  have hnum : (1 : ℝ) ≤ |(n : ℝ)| := by
    rcases le_total n 0 with h | h
    · have hnle : n ≤ -1 := by omega
      have hr : (n : ℝ) ≤ -1 := by exact_mod_cast hnle
      rw [abs_of_neg (by linarith : (n : ℝ) < 0)]
      linarith
    · have hnge : 1 ≤ n := by omega
      have hr : (1 : ℝ) ≤ n := by exact_mod_cast hnge
      rw [abs_of_pos (by linarith : (0 : ℝ) < n)]
      exact hr
  rw [hn, Subgroup.coe_zpow, zpow_smul_axis _ _ _ htrans, ha.dist_eq, Real.dist_eq] at hsmall
  simp only [zero_add, zero_sub, abs_neg, abs_mul, abs_of_pos hP] at hsmall
  nlinarith

/-- The previous theorem on the exact original raw primitive axes of the
same actual deck action, without assuming a PrimitiveGeometry short Finset. -/
theorem raw_short_or_thick_axis (u : PrimitiveAxis (DeckGroup Γ) univ) :
    u.period < 2*epsilon ∨ ∃ t : ℝ, ∀ δ : Γ, δ ≠ 1 →
      2*epsilon ≤ dist (u.axis t) ((δ : SL(2, ℝ)) • u.axis t) := by
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck=deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have htrans (t : ℝ) : (γ : SL(2, ℝ)) • u.axis t=u.axis (t+u.period) := by
    have h := u.translates t
    rwa [hdeck, deckEquiv_apply] at h
  have hp : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η^m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hdeck]
  have h := short_or_thick_axis Γ γ u.axis u.isometry u.period u.period_pos htrans hp
  simpa only [epsilon, show (2:ℝ)*(1/4)=1/2 by norm_num] using h

end WP.Geometry.HyperbolicThin
