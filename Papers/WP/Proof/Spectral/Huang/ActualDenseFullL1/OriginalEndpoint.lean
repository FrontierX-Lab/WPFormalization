import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.EndpointWaist
import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingDense
import Papers.WP.Proof.Spectral.ActualOrbitalSplit.Literal
import Papers.WP.Proof.Local.DenseNonsimpleL1.Regime

/-! The original cusp-dominated concentration of Appendix U.1 follows
from two separate second moments on a single WP realization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open scoped Topology
universe u v w z

namespace WP.V5.DenseFullL1
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.Stage1.SmallWaist WP.V5.Stage1.OrbitalEndpoint WP.V5.OrbitalPartition
open WP.V5.ActualOrbitalSplit WP.V5.DenseSimple WP.V5.DenseNonsimpleL1
open WP.V5.AHPairWindows WP.V5.NSSecond WP.V5.NonsimpleL2 WP.V5.DenseNonsimpleMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (Top : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A Top)
  (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W0)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)

include N in
private theorem original_nonsimple_l1_from_physical_cut (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    (∀ᶠ j in atTop, Integrable (fun X => nonsimpleOrbital (A.model (gs j) (ns j) X) f T/(ns j : ℝ))
      (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X, |nonsimpleOrbital (A.model (gs j) (ns j) X) f T/(ns j : ℝ) -
      criticalNonsimpleFunctional M f T| ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  let μ := fun j => wpProbability G (gs j) (ns j)
  let V (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    nonsimpleOrbital (A.model (gs j) (ns j) X) f T
  let D (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    disjointTracePairSum (A.model (gs j) (ns j) X) f f T
  let E (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    intersectingPairSum (A.model (gs j) (ns j) X) f f T
  let F (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := V j X/(ns j : ℝ)
  let a := criticalNonsimpleFunctional M f T
  have hn := cusps_tendsto gs ns hg hd
  have hP := actual_wp_probability_eventually (G:=G) gs ns hg hn
  have hOrd := original_nonsimple_signed_dense_first_mean A AC.complete_domain W0 Slices M N Top
    gs ns hg hd f T B hf
  have hFInt : ∀ᶠ j in atTop, Integrable (F j) (μ j) := hOrd.1.mono (fun _ hj => hj.div_const _)
  have hLead := original_dense_signed_leading_cut_expectation A AC.complete_domain W0 Slices M N Top
    gs ns hg hd f f T B B hf hf
  have hD : Tendsto (fun j => (∫ X, D j X ∂μ j)/(ns j : ℝ)^2) atTop (𝓝 (a*a)) := by
    have ht := hLead.1.add hLead.2
    simp only [add_zero] at ht
    apply ht.congr
    intro j
    rw [←add_div]
    ring
  obtain ⟨⟨K,_,hData⟩,_⟩ := original_dense_signed_disjoint_nonsimple_mixed A AC.complete_domain W0 Slices M N
    Top gs ns hg hd f f T B B hf hf
  have hE : Tendsto (fun j => (∫ X, E j X ∂μ j)/(ns j : ℝ)^2) atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ ((tendsto_const_div_atTop_nhds_zero_nat (K*B*B)).comp hn)
    filter_upwards [hData,hn.eventually_ge_atTop 1] with j hj hnj
    have hnjR : 0 < (ns j : ℝ) := by exact_mod_cast (show 0 < ns j by omega)
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (ns j : ℝ))]
    calc
      _ ≤ (K*B*B*(ns j : ℝ))/(ns j : ℝ)^2 :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hj.2.2) (sq_nonneg _)
      _ = (K*B*B)/(ns j : ℝ) := by field_simp
  have hEq (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :
      (F j X)^2 = (D j X+E j X)/(ns j : ℝ)^2 := by
    dsimp only [F,D,E,V]
    rw [disjointTracePairSum_eq_product_sub_overlap,sub_add_cancel,div_pow,pow_two (nonsimpleOrbital _ _ _)]
  have hInt2 : ∀ᶠ j in atTop, Integrable (fun X => (F j X)^2) (μ j) := by
    filter_upwards [hData] with j hj
    simp_rw [hEq]
    exact (hj.2.1.add hj.1).div_const _
  have hSecond : Tendsto (fun j => ∫ X, (F j X)^2 ∂μ j) atTop (𝓝 (a*a)) := by
    have ht := hD.add hE
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hData] with j hj
    simp_rw [hEq,integral_div]
    have hDE : (∫ X, D j X+E j X ∂μ j) = (∫ X, D j X ∂μ j)+(∫ X, E j X ∂μ j) :=
      integral_add (show Integrable (D j) (μ j) from hj.2.1) (show Integrable (E j) (μ j) from hj.1)
    rw [hDE,add_div]
  have hSq := centered_square_tendsto_of_upper μ F a _ _ hOrd.2 hSecond (by rw [pow_two]) (by
    filter_upwards [hP,hFInt,hInt2] with j hp hi hs
    exact ⟨hp,hi,hs,le_rfl⟩)
  refine ⟨hFInt,centered_abs_tendsto_of_square μ F a hSq ?_⟩
  filter_upwards [hP,hFInt,hInt2] with j hp hi hs
  let : IsProbabilityMeasure (μ j) := hp
  exact ⟨hp,hi.aestronglyMeasurable,(centered_square_integral hi hs a).1⟩

variable (MI : MirzakhaniIntegration G H Top)

include N MI in
/-- The same original signed all-repetition orbital statistic in (19.8),
with growing genus and n/g tending to infinity. U.3 and the short-waist
bound prove the simple part. U.2 on the exact disjoint cut, with the actual
overlap error, proves the nonsimple part. The two L1 errors add. -/
theorem original_cusp_diverging_genus_orbital_law (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hr : Tendsto (fun j => (gs j : ℝ)/(ns j : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      huangPrimitiveOrbital H X f T/(ns j : ℝ)) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      |huangPrimitiveOrbital H X f T/(ns j : ℝ)-criticalOrbitalFunctional M f T|
      ∂wpProbability G (gs j) (ns j)) atTop (𝓝 0) := by
  have hd := dense_ratio_of_cusp_regime gs ns hg hn hr
  have hSupp : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-T) (b:=T))
    intro t ht
    exact abs_le.mp (le_of_not_gt (fun h => ht (hf.2.2.2.2.2 t h)))
  have hS := original_full_simple_endpoint_waist_l1 H Top MI A AC SB W0 Slices M N gs ns hg hd f hsm
    hSupp hf.2.2.2.1
  have hN := original_nonsimple_l1_from_physical_cut Top A AC SB W0 Slices M N gs ns hg hd f T B hf
  let μ := fun j => wpProbability G (gs j) (ns j)
  let S (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) := fullStatistic H f X/(ns j : ℝ)
  let Q (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :=
    nonsimpleOrbital (A.model (gs j) (ns j) X) f T/(ns j : ℝ)
  let a := criticalSimpleFunctional P G f
  let b := criticalNonsimpleFunctional M f T
  have hEq (j : ℕ) (X : G.Moduli (gs j) (ns j) (fun _ => 0)) :
      huangPrimitiveOrbital H X f T/(ns j : ℝ) = S j X + Q j X := by
    rw [original_orbital_eq_simple_add_nonsimple A Top AC X f T B hf, add_div]
  refine ⟨?_,?_⟩
  · filter_upwards [hS.1,hN.1] with j hSi hNi
    simp_rw [hEq]
    exact hSi.add hNi
  · have ht := hS.2.add hN.2
    simp only [add_zero] at ht
    apply squeeze_zero' (Eventually.of_forall (fun j =>
      integral_nonneg (fun _ => abs_nonneg _))) ?_ ht
    filter_upwards [hS.1,hN.1,actual_wp_probability_eventually (G:=G) gs ns hg
      (cusps_tendsto gs ns hg hd)] with j hSi hNi hp
    let : IsProbabilityMeasure (μ j) := hp
    have ihS : Integrable (fun X => S j X-a) (μ j) := (show Integrable (S j) (μ j) from hSi).sub
      (integrable_const a)
    have ihN : Integrable (fun X => Q j X-b) (μ j) := (show Integrable (Q j) (μ j) from hNi).sub
      (integrable_const b)
    have hInt : (∫ X, |S j X-a| + |Q j X-b| ∂μ j) =
        (∫ X, |S j X-a| ∂μ j)+(∫ X, |Q j X-b| ∂μ j) := integral_add ihS.abs ihN.abs
    change ∫ X, |huangPrimitiveOrbital H X f T/(ns j : ℝ)-criticalOrbitalFunctional M f T| ∂μ j ≤
      (∫ X, |S j X-a| ∂μ j)+(∫ X, |Q j X-b| ∂μ j)
    simp_rw [hEq,show criticalOrbitalFunctional M f T = a+b from rfl,
      show ∀ X, S j X+Q j X-(a+b) = (S j X-a)+(Q j X-b) from fun _ => by ring]
    rw [←hInt]
    exact integral_mono (ihS.add ihN).abs (ihS.abs.add ihN.abs) (fun X => abs_add_le _ _)

end WP.V5.DenseFullL1
