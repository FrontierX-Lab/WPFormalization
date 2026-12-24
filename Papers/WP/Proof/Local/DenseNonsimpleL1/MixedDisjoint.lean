import Papers.WP.Proof.Local.DenseNonsimpleL1.Signed
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairWP

/-! The original signed ordered nonsimple pair product in Appendix U. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open Set Filter MeasureTheory
open scoped Classical ENNReal Topology BigOperators

namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.V5.OrbitalPartition WP.V5.Local

/-- The unbased ordered pairs of original primitive traces with disjoint
images. The two actual repetition weights keep their signs. -/
def disjointTracePairSum (B : BorderedGeometry.{u,v}) (f q : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ γ ∈ nonsimpleCatalogue B T, ∑ δ ∈ nonsimpleCatalogue B T,
    if Disjoint (B.curves.trace γ.val) (B.curves.trace δ.val) then
      primitiveWeight B f T γ.val*primitiveWeight B q T δ.val else 0

theorem disjointTracePairSum_eq_product_sub_overlap (B : BorderedGeometry.{u,v})
    (f q : ℝ → ℝ) (T : ℝ) :
    disjointTracePairSum B f q T =
      nonsimpleOrbital B f T*nonsimpleOrbital B q T-intersectingPairSum B f q T := by
  rw [eq_sub_iff_add_eq, nonsimple_product_eq_primitive_pairs]
  unfold disjointTracePairSum intersectingPairSum
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro γ _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro δ _
  split_ifs <;> simp_all

end WP.V5.NSSecond

namespace WP.V5.DenseNonsimpleL1
open WP WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.OrbitalPartition WP.V5.NonsimpleL2 WP.V5.DenseNonsimpleMean
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.OrbitalEndpoint WP.V5.NSSecond WP.V5.DenseOverlap

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u,v,w,z} G H)

include hcA W Slices N Top in
/-- Two signed tests on the same surface, with all repetitions and the
actual `n²` normalization in the diverging-genus endpoint regime. -/
theorem original_dense_signed_nonsimple_mixed_product
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let μ := fun m => wpProbability G (gs m) (ns m)
    let F := fun m X => nonsimpleOrbital (A.model (gs m) (ns m) X) f T
    let Q := fun m X => nonsimpleOrbital (A.model (gs m) (ns m) X) q T
    (∀ᶠ m in atTop, Integrable (fun X => F m X*Q m X) (μ m)) ∧
      Tendsto (fun m => (∫ X,F m X*Q m X ∂μ m)/(ns m:ℝ)^2) atTop
        (𝓝 (criticalNonsimpleFunctional M f T*criticalNonsimpleFunctional M q T)) := by
  intro μ F₀ Q₀
  let Xs m := G.Moduli (gs m) (ns m) (fun _ => 0)
  let F m (X : Xs m) := F₀ m X/(ns m:ℝ)
  let Q m (X : Xs m) := Q₀ m X/(ns m:ℝ)
  let a := criticalNonsimpleFunctional M f T
  let b := criticalNonsimpleFunctional M q T
  let E m (X : Xs m) := F m X-a
  let D m (X : Xs m) := Q m X-b
  have hF := original_nonsimple_dense_signed_l2_data A hcA W Slices M N Top gs ns hg hd f T B hf
  have hQ := original_nonsimple_dense_signed_l2_data A hcA W Slices M N Top gs ns hg hd q T C hq
  have hFMean := original_nonsimple_signed_dense_first_mean A hcA W Slices M N Top gs ns hg hd f T B hf
  have hQMean := original_nonsimple_signed_dense_first_mean A hcA W Slices M N Top gs ns hg hd q T C hq
  have hData : ∀ᶠ m in atTop, IsProbabilityMeasure (μ m) ∧
      Integrable (fun X => F m X*Q m X) (μ m) ∧
      Integrable (fun X => E m X*D m X) (μ m) ∧
      Integrable (fun X => (E m X)^2) (μ m) ∧ Integrable (fun X => (D m X)^2) (μ m) := by
    filter_upwards [hF.2,hQ.2] with m hm hqₘ
    have : IsProbabilityMeasure (μ m) := hm.1
    have hE : MemLp (E m) 2 (μ m) :=
      (memLp_two_iff_integrable_sq (hm.2.1.sub aestronglyMeasurable_const)).mpr hm.2.2
    have hD : MemLp (D m) 2 (μ m) :=
      (memLp_two_iff_integrable_sq (hqₘ.2.1.sub aestronglyMeasurable_const)).mpr hqₘ.2.2
    have hFe : E m + (fun _ => a) = F m := funext fun X => sub_add_cancel (F m X) a
    have hQe : D m + (fun _ => b) = Q m := funext fun X => sub_add_cancel (Q m X) b
    have hFₘ : MemLp (F m) 2 (μ m) := hFe ▸ hE.add (memLp_const a)
    have hQₘ : MemLp (Q m) 2 (μ m) := hQe ▸ hD.add (memLp_const b)
    exact ⟨hm.1,hFₘ.integrable_mul hQₘ,hE.integrable_mul hD,hm.2.2,hqₘ.2.2⟩
  have hCross : Tendsto (fun m => ∫ X,E m X*D m X ∂μ m) atTop (𝓝 0) := by
    have hSmall := (hF.1.add hQ.1).div_const 2
    simp only [zero_add,zero_div] at hSmall
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hData,hSmall.eventually_lt_const hη] with m hm hSm
    obtain ⟨_,_,hInt,hE,hD⟩ := hm
    rw [Real.dist_eq,sub_zero]
    have hSq : Integrable (fun X => ((E m X)^2+(D m X)^2)/2) (μ m) :=
      (hE.add hD).div_const 2
    refine (abs_integral_le_integral_abs.trans
      (integral_mono hInt.abs hSq (fun X => ?_))).trans_lt ?_
    · simp only [abs_mul]
      nlinarith [sq_nonneg (|E m X|-|D m X|),sq_abs (E m X),sq_abs (D m X)]
    · rw [integral_div,integral_add hE hD]
      exact hSm
  have hBound : Tendsto (fun m => ∫ X,F m X*Q m X ∂μ m) atTop (𝓝 (a*b)) := by
    have h := (((hCross.add (hFMean.2.const_mul b)).add (hQMean.2.const_mul a)).sub_const (a*b))
    rw [show 0+b*a+a*b-a*b = a*b by ring] at h
    apply h.congr'
    filter_upwards [hData,hFMean.1,hQMean.1] with m hm hfₘ hqₘ
    obtain ⟨hProb,_,hED,_,_⟩ := hm
    let : IsProbabilityMeasure (μ m) := hProb
    have hFₘ : Integrable (F m) (μ m) := hfₘ.div_const _
    have hQₘ : Integrable (Q m) (μ m) := hqₘ.div_const _
    calc
      _ = ∫ X,E m X*D m X+b*F m X+a*Q m X-a*b ∂μ m := by
        have hL : Integrable (fun X => E m X*D m X+b*F m X) (μ m) :=
          hED.add (hFₘ.const_mul b)
        have hI : Integrable (fun X => E m X*D m X+b*F m X+a*Q m X) (μ m) :=
          hL.add (hQₘ.const_mul a)
        rw [integral_sub hI (integrable_const (a*b)),integral_add hL (hQₘ.const_mul a),
          integral_add hED (hFₘ.const_mul b),integral_const_mul,integral_const_mul]
        have hUniv : (μ m) (univ : Set (Xs m)) = 1 := hProb.measure_univ
        rw [MeasureTheory.integral_const (μ := μ m),measureReal_def,hUniv,ENNReal.toReal_one,one_smul]
      _ = _ := integral_congr_ae (Eventually.of_forall (fun X => by dsimp only [E,D]; ring))
  have hNorm (m : ℕ) (X : Xs m) : F m X*Q m X = F₀ m X*Q₀ m X/(ns m:ℝ)^2 := by
    simp only [F,Q,div_mul_div_comm,pow_two]
  constructor
  · filter_upwards [hData,(dense_cusps_tendsto gs ns hg hd).eventually_ge_atTop 1]
      with m hm hnm
    have hne : (ns m:ℝ) ≠ 0 := by exact_mod_cast (show ns m ≠ 0 by omega)
    exact (hm.2.1.mul_const ((ns m:ℝ)^2)).congr (Eventually.of_forall (fun X => by
      change _* (ns m:ℝ)^2 = _
      rw [hNorm,div_mul_cancel₀ _ (pow_ne_zero _ hne)]))
  · apply hBound.congr
    intro m
    simp_rw [hNorm]
    rw [integral_div]

include hcA W Slices N Top in
/-- The original signed disjoint trace contribution converges to the
product of the two endpoint orbitals. The overlap retains coincident pairs,
and its absolute expectation has the original `O(n)` bound. -/
theorem original_dense_signed_disjoint_nonsimple_mixed
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C) :
    let μ := fun m => wpProbability G (gs m) (ns m)
    let D := fun m X => disjointTracePairSum (A.model (gs m) (ns m) X) f q T
    let E := fun m X => intersectingPairSum (A.model (gs m) (ns m) X) f q T
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ m in atTop, Integrable (E m) (μ m) ∧ Integrable (D m) (μ m) ∧
      (∫ X, |E m X| ∂μ m) ≤ K*B*C*(ns m:ℝ)) ∧
    Tendsto (fun m => (∫ X,D m X ∂μ m)/(ns m:ℝ)^2) atTop
      (𝓝 (criticalNonsimpleFunctional M f T*criticalNonsimpleFunctional M q T)) := by
  intro μ D E
  let F m (X : G.Moduli (gs m) (ns m) (fun _ => 0)) :=
    nonsimpleOrbital (A.model (gs m) (ns m) X) f T*nonsimpleOrbital (A.model (gs m) (ns m) X) q T
  obtain ⟨hF,hLim⟩ := original_dense_signed_nonsimple_mixed_product A hcA W Slices M N Top
    gs ns hg hd f q T B C hf hq
  obtain ⟨K,hK,hBound⟩ := actual_intersecting_pair_wp_dense A Top hcA W Slices T hf.1 gs ns hg hd
  have hData : ∀ᶠ m in atTop, Integrable (E m) (μ m) ∧ Integrable (D m) (μ m) ∧
      (∫ X, |E m X| ∂μ m) ≤ K*B*C*(ns m:ℝ) := by
    filter_upwards [hBound,hF,hg.eventually_ge_atTop 3] with m hm hFm hgm
    have hm' := hm f q B C hf.2.1 hq.2.1 hf.2.2.2.2.1 hq.2.2.2.2.1
    have hs : Stable (gs m) (ns m) := by unfold Stable; omega
    have hMeas := actual_intersectingPairSum_measurable SB hs f q hf.2.2.1 hq.2.2.1 T
    have hE : Integrable (E m) (μ m) := ⟨hMeas.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr
      (by simpa only [Real.norm_eq_abs, lt_top_iff_ne_top] using hm'.trans_lt ENNReal.ofReal_lt_top)⟩
    refine ⟨hE,(hFm.sub hE).congr (Eventually.of_forall (fun X =>
      (disjointTracePairSum_eq_product_sub_overlap (A.model (gs m) (ns m) X) f q T).symm)),?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => abs_nonneg _))
      hMeas.abs.aestronglyMeasurable]
    have hb : 0 ≤ B := hf.2.1
    have hc : 0 ≤ C := hq.2.1
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ K*B*C*(ns m:ℝ) by positivity)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm'
  refine ⟨⟨K,hK,hData⟩,?_⟩
  have hns := dense_cusps_tendsto gs ns hg hd
  have hns' := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hns
  have hErr : Tendsto (fun m => (∫ X,E m X ∂μ m)/(ns m:ℝ)^2) atTop (𝓝 0) := by
    have hSmall := hns'.const_div_atTop (K*B*C)
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [hData,hns.eventually_ge_atTop 1,hSmall.eventually_lt_const hη] with m hm hn hSm
    have hp : 0 < (ns m:ℝ) := by exact_mod_cast (show 0 < ns m by omega)
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (sq_nonneg (ns m:ℝ))]
    calc
      _ ≤ (K*B*C*(ns m:ℝ))/(ns m:ℝ)^2 :=
        div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans hm.2.2) (sq_nonneg _)
      _ = (K*B*C)/(ns m:ℝ) := by rw [pow_two,div_mul_eq_div_div, mul_div_cancel_right₀ _ hp.ne']
      _ < η := hSm
  have h := hLim.sub hErr
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [hData,hF] with m hm hFm
  change (∫ X,F m X ∂μ m)/(ns m:ℝ)^2 - (∫ X,E m X ∂μ m)/(ns m:ℝ)^2 = _
  rw [←sub_div,←integral_sub (show Integrable (F m) (μ m) from hFm) hm.1]
  apply congrArg (fun y : ℝ => y/(ns m:ℝ)^2)
  exact integral_congr_ae (Eventually.of_forall (fun X =>
    (disjointTracePairSum_eq_product_sub_overlap (A.model (gs m) (ns m) X) f q T).symm))

end WP.V5.DenseNonsimpleL1
