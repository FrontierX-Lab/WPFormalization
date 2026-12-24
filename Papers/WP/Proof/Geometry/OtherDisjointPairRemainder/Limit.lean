import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.RealBounds

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T)

include MI in
/-- The complete non-leading disjoint ordered-pair contribution is
absolutely negligible at scale g². All actual genus and cusp allocations
were bounded upstream; no desired moment is a premise of this theorem. -/
theorem weighted_absolute_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀x,(∀i,x i∈Icc (0 : ℝ) L) → |F x|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),|weightedSum H T X L F|
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨M,_hM,hM⟩ := weighted_linear_bound H T MI gs ns hg lam hlam hdensity L hL F hF C hbound
  have ht := (tendsto_const_div_atTop_nhds_zero_nat M).comp hg
  apply squeeze_zero' (Eventually.of_forall fun j =>
    div_nonneg (integral_nonneg fun _ => abs_nonneg _) (sq_nonneg _)) ?_ ht
  filter_upwards [hM,hg.eventually_ge_atTop 1] with j hj hgj
  have hpos : 0<(gs j : ℝ) := by exact_mod_cast (show 0<gs j by omega)
  calc
    _ ≤ (M*(gs j : ℝ))/(gs j : ℝ)^2 := div_le_div_of_nonneg_right hj.2 (sq_nonneg _)
    _ = M/(gs j : ℝ) := by field_simp

include MI in
theorem weighted_second_scale_zero (gs ns : ℕ→ℕ) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0≤L) (F : (Fin 2→ℝ)→ℝ) (hF : Measurable F)
    (C : ℝ) (hbound : ∀x,(∀i,x i∈Icc (0 : ℝ) L) → |F x|≤C) :
    Tendsto (fun j =>
      (∫X : G.Moduli (gs j) (ns j) (fun _ => 0),weightedSum H T X L F
        ∂wpProbability G (gs j) (ns j))/(gs j : ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' (Eventually.of_forall fun j => ?_)
    (weighted_absolute_second_scale_zero H T MI gs ns hg lam hlam hdensity L hL F hF C hbound)
  rw [Real.norm_eq_abs,abs_div]
  have hden : |(gs j : ℝ)^2|=(gs j : ℝ)^2 := abs_of_nonneg (sq_nonneg _)
  rw [hden]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (sq_nonneg _)

end WP.V5.Stage1.OtherDisjointPairs
