import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapPairMoment
import Papers.WP.Proof.Spectral.Huang.FirstMoment.SourceProbability
import Mathlib.Probability.Moments.Variance

/-! The same native fixed-score count has the requisite first-moment
identity and a variance upper bound on the original WP sample. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter ProbabilityTheory
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Classical Topology
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.EndpointWaists WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.Critical WP.RandomGeometry WP.V5.DenseAllrCutCode

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
  (β : ∀ X : G.Moduli g n (fun _=>0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T)
  (t a b W : ℝ)

local notation "C" X:max => NativeScoreCapCandidates A hc T β X t (Ioc a b)
local notation "J" => CapStarAllocation g n 2 (fun _ => a) (fun _ => b)

include Slices MI Col in
theorem native_score_cap_mean_and_variance_le
    (hg : 2 ≤ g) (hn : 2 ≤ n)
    (hLabels : SourceLabelsAgree A hc β W₀ (show WP.Stable g n by unfold WP.Stable; omega))
    (hW : W < 2*epsilon) (hW' : W < 2*Real.arsinh 1)
    (hLen : ∀ X (s : C X), (A.model g n X).curves.length (s.2.2.val.val 0) ≤ W)
    (hSub : ∀ (j : J) i, capStarScoreWindow P g n 2 (fun q => (j q).val)
      (fun _ => 0) (fun _ => t) i ⊆ Icc 0 W) :
    let μ := wpProbability G g n
    let Z := fun X => (Fintype.card (C X) : ℝ)
    let m := ∫ X, (capScoreCount H X t (Ioc a b) : ℝ) ∂μ
    MemLp Z 2 μ ∧ (∫ X, Z X ∂μ) = m ∧
      variance Z μ ≤ disjointCapRectangleMoment T g n 2
          (fun _ => 0) (fun _ => t) (fun _ => a) (fun _ => b) +
        remainderCapRectangleMoment H T g n 2 (fun _ => 0) (fun _ => t) (fun _ => a) (fun _ => b) +
          m - m^2 := by
  intro μ Z m
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  let _ : IsProbabilityMeasure μ :=
    WP.V5.Spectral.SharpFirstMoment.positive_cusps_probability G g n hs (by omega)
  have h1 : 1 ≤ g := by omega
  have h11 : (g,n) ≠ (1,1) := by
    intro h
    have := congrArg Prod.fst h
    change g = 1 at this
    omega
  have h20 : (g,n) ≠ (2,0) := by
    intro h
    have := congrArg Prod.snd h
    change n = 0 at this
    omega
  let κ (X : G.Moduli g n (fun _=>0)) := Fintype.card (C X)
  obtain ⟨hMeas,hNativeMean⟩ := native_score_cap_count_mean_eq A hc T β W₀ Slices MI hs h1
    hLabels h11 h20 t (Ioc a b)
  have hLp : MemLp Z 2 μ := by
    have hb (X : G.Moduli g n (fun _=>0)) : κ X ≤ 3*g+n-3 := by
      let f (s : C X) := (A.primitiveEquiv g n X).symm (s.2.2.val.val 0)
      have hf (s : C X) : f s ∈ H.shortPrimitive X W := by
        apply (H.mem_shortPrimitive X W (f s)).mpr
        rw [←A.length_eq g n X (f s)]
        simpa only [f, Equiv.apply_symm_apply] using hLen X s
      let e (s : C X) : ↥(H.shortPrimitive X W) := ⟨f s,hf s⟩
      have he : Function.Injective e := fun u v h =>
        native_score_cap_waist_injective A hc T β h1 X t (Ioc a b)
          ((A.primitiveEquiv g n X).symm.injective (congrArg Subtype.val h))
      have hh := Fintype.card_le_of_injective e he
      rw [Fintype.card_coe] at hh
      have hTop := shortPrimitive_card_add_three_le T Col W hW' X
      change Fintype.card (C X) ≤ _
      omega
    have hNat := nat_bounded_ennreal_memLp (fun X => (κ X : ℝ≥0∞)) hMeas _
      (fun X => Nat.cast_le.mpr (hb X)) μ 2
    simpa only [ENNReal.toReal_natCast] using hNat
  have hMean : (∫ X, Z X ∂μ) = m := by
    have hi := hLp.integrable (by norm_num)
    have ho := capScoreCount_integrable H T MI hg (n := n) t (Ioc a b)
    have left : (∫ X, Z X ∂μ) = (∫⁻ X, (κ X : ℝ≥0∞) ∂μ).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
        hi.aestronglyMeasurable]
      simp only [κ,ENNReal.ofReal_natCast]
    have right : m = (∫⁻ X, (capScoreCount H X t (Ioc a b) : ℝ≥0∞) ∂μ).toReal := by
      dsimp only [m,μ]
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
        ho.aestronglyMeasurable]
      simp only [ENNReal.ofReal_natCast]
    rw [left,right]
    exact congrArg ENNReal.toReal hNativeMean
  let F (X : G.Moduli g n (fun _=>0)) :=
    Nat.card (CapRectangleTuple H X W (fun _ : Fin 2 => 0) (fun _ => t) (fun _ => a) (fun _ => b))
  have hIntF : Integrable (fun X => (F X : ℝ)) μ := by
    simp only [F, capRectangleTuple_card H h1 hn, Nat.cast_sum]
    apply integrable_finsetSum
    intro j _
    exact generalPlanarWindowCount_integrable H T Col MI h1 _ W hW'
      _ (fun _ => measurableSet_Ioc) (hSub j) μ
  have hf (X : G.Moduli g n (fun _=>0)) :
      Z X*(Z X-1) = (((κ X).descFactorial 2 : ℕ) : ℝ) := by
    let k := κ X
    change (k:ℝ)*((k:ℝ)-1) = (k.descFactorial 2:ℝ)
    rw [Nat.descFactorial_succ,Nat.descFactorial_one]
    by_cases hk : k=0
    · simp [hk]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
      ring
  have hFact : (∫ X, Z X*(Z X-1) ∂μ) ≤ ∫ X, (F X:ℝ) ∂μ := by
    have hm : AEStronglyMeasurable (fun X => Z X*(Z X-1)) μ :=
      hLp.aestronglyMeasurable.mul (hLp.aestronglyMeasurable.sub aestronglyMeasurable_const)
    have hn' : ∀ᵐ X ∂μ, 0 ≤ Z X*(Z X-1) :=
      ae_of_all _ fun X => (hf X).symm ▸ Nat.cast_nonneg _
    obtain ⟨_,hLaw⟩ := native_score_pair_window_law A hc T β t a b W W₀ Slices MI Col
      hg hn hLabels hW' hSub
    rw [integral_eq_lintegral_of_nonneg_ae hn' hm,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => Nat.cast_nonneg _)
        hIntF.aestronglyMeasurable]
    simp_rw [hf,ENNReal.ofReal_natCast]
    have hTop : (∫⁻ X, (F X:ℝ≥0∞) ∂μ) ≠ ⊤ := by
      simpa only [ENNReal.ofReal_natCast] using
        (lintegral_ofReal_ne_top_iff_integrable hIntF.aestronglyMeasurable
          (Eventually.of_forall fun _ => Nat.cast_nonneg _)).mpr hIntF
    apply ENNReal.toReal_mono hTop
    rw [←hLaw]
    exact lintegral_mono fun X => native_score_cap_second_factorial_le A hc T β X t a b W h1 hW (hLen X)
  have hOld := original_cap_factorial_moment_decomposition H T Col MI hg hn W hW'
    (fun _ : Fin 2 => 0) (fun _ => t) (fun _ => a) (fun _ => b) hSub
  change (∫ X, (F X:ℝ) ∂μ) = _ at hOld
  have hI := hLp.integrable (by norm_num)
  have hI2 := (memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).mp hLp
  have hDecomp : (∫ X, Z X*(Z X-1) ∂μ) = (∫ X, Z X^2 ∂μ) - m := by
    have hp : (fun X => Z X*(Z X-1)) = fun X => Z X^2-Z X := funext fun X => by ring
    rw [hp,integral_sub hI2 hI,hMean]
  rw [hDecomp,hOld] at hFact
  refine ⟨hLp,hMean,?_⟩
  rw [variance_eq_sub hLp,hMean]
  change (∫ X, Z X^2 ∂μ) - m^2 ≤ _
  linarith only [hFact]

private theorem capMarkGammaLaw_Ioc_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    0 < (capMarkGammaLaw : Measure ℝ).real (Ioc a b) := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  change 0 < (volume.withDensity (gammaPDF (1/2) 1)) (Ioc a b)
  rw [withDensity_apply _ measurableSet_Ioc]
  have hMeas : Measurable (gammaPDF (1/2) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  apply (lintegral_pos_iff_support hMeas).mpr
  have h : Ioc a b ⊆ Function.support (gammaPDF (1/2) 1) := by
    intro x hx
    have hx₀ : 0 < x := ha.trans_lt hx.1
    apply ne_of_gt
    rw [gammaPDF_of_nonneg hx₀.le]
    positivity
  have hpos : 0 < ((volume : Measure ℝ).restrict (Ioc a b)) (Ioc a b) := by
    rw [Measure.restrict_apply_self,Real.volume_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact hpos.trans_le (measure_mono h)

section Subcubic

variable (ng : ℕ → ℕ)
  (labels : ∀ g, ∀ X : G.Moduli g (ng g) (fun _=>0), Fin (ng g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (ng g) X).surface).group)

include Slices MI Col in
/-- Original native marked counts have actual first means and an
asymptotic upper bound for the variance from the true two-cut law. -/
theorem native_subcubic_score_moment_bounds (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgree A hc (labels g) W₀ hs)
    (R₀ : ℝ) (hR : 0 ≤ R₀) :
    let c := R₀^2*(capMarkGammaLaw : Measure ℝ).real (Ioc 1 2)
    let μ g := wpProbability G g (ng g)
    let Z (g : ℕ) (X : G.Moduli g (ng g) (fun _=>0)) :=
      (Fintype.card (NativeScoreCapCandidates A hc T (labels g) X R₀ (Ioc 1 2)):ℝ)
    (∀ᶠ g in atTop, IsProbabilityMeasure (μ g) ∧ MemLp (Z g) 2 (μ g)) ∧
    Tendsto (fun g => ∫ X, Z g X ∂μ g) atTop (𝓝 c) ∧
    ∀ v : ℝ, c < v → ∀ᶠ g in atTop, variance (Z g) (μ g) < v := by
  intro c μ Z
  let L g := R₀*2/(denseEpsilon g (ng g)*denseS P g (ng g))
  let m g := ∫ X : G.Moduli g (ng g) (fun _=>0),
    (capScoreCount H X R₀ (Ioc 1 2):ℝ) ∂μ g
  let D g := disjointCapRectangleMoment T g (ng g) 2
    (fun _ => 0) (fun _ => R₀) (fun _ => 1) (fun _ => 2)
  let N g := remainderCapRectangleMoment H T g (ng g) 2
    (fun _ => 0) (fun _ => R₀) (fun _ => 1) (fun _ => 2)
  have hm : Tendsto m atTop (𝓝 c) := original_cap_score_prefix_mean_tendsto H T MI
    ng hn hsub R₀ 1 2 hR (by norm_num) (by norm_num)
  have hd : Tendsto D atTop (𝓝 (c^2)) := by
    have ht := original_ordered_disjoint_cap_factorial_block_tendsto T MI ng hn hsub 1
      (fun _ => 0) (fun _ => R₀) (fun _ => 1) (fun _ => 2)
      (fun _ => le_rfl) (fun _ => hR) (fun _ => by norm_num) (fun _ => by norm_num)
    simpa [D,c,Fin.prod_univ_two,pow_two] using ht
  have hN : Tendsto N atTop (𝓝 0) :=
    remainderCapRectangleMoment_tendsto_zero T Col MI ng hn hsub 2
      (fun _ => 0) (fun _ => R₀) (fun _ => 1) (fun _ => 2)
      R₀ 2 1 hR (by norm_num) (by norm_num) (fun _ => le_rfl)
      (fun _ => hR) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
  have hvar : Tendsto (fun g => D g + N g + m g - (m g)^2) atTop (𝓝 c) := by
    simpa only [add_zero,add_sub_cancel_left] using ((hd.add hN).add hm).sub (hm.pow 2)
  have hL : Tendsto L atTop (𝓝 0) := subcubic_physical_waist_zero P ng hn hsub R₀ 2
  have hδ : 0 < (2:ℝ)*epsilon := by norm_num [epsilon]
  have hδ' : 0 < 2*Real.arsinh 1 :=
    mul_pos (by norm_num) (Real.arsinh_pos_iff.mpr zero_lt_one)
  have hReady : ∀ᶠ g in atTop, MemLp (Z g) 2 (μ g) ∧
      (∫ X, Z g X ∂μ g) = m g ∧ variance (Z g) (μ g) ≤ D g+N g+m g-(m g)^2 := by
    filter_upwards [hL.eventually_lt_const hδ,hL.eventually_lt_const hδ',
      eventually_ge_atTop (2:ℕ),(dense_cusps_tendsto ng hn).eventually_ge_atTop 2]
      with g hL₁ hL₂ hg hn₂
    have hpos := dense_parameters_positive P g (ng g) (by omega) hn₂
    have hbound (j : ℕ) (hm : capMark g (ng g) (j+2) ≤ 2) :
        capScoreRadius P g (ng g) (j+2) R₀ ≤ L g := by
      have he := hpos.2.1
      have hS := hpos.2.2.2.2
      have heq : capScoreRadius P g (ng g) (j+2) R₀ =
          R₀*capMark g (ng g) (j+2)/(denseEpsilon g (ng g)*denseS P g (ng g)) := by
        unfold capScoreRadius capMark
        field_simp [he.ne', hS.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm hR) (mul_pos he hS).le
    refine native_score_cap_mean_and_variance_le A hc T (labels g) W₀ Slices MI Col
      R₀ 1 2 (L g) hg hn₂ (hLabels g _) hL₁ hL₂ ?_ ?_
    · intro Y q
      have hmark := q.1.property
      simp only [capScoreMarkIndices, Finset.mem_filter] at hmark
      exact (q.2.2.val.property.2.2.2 (0 : Fin 1)).trans (hbound _ hmark.2.2)
    · intro j i x hx
      have hlow : 0 < x := by
        simpa only [capStarScoreWindow, mem_Ioc, capScoreRadius, zero_mul, zero_div] using hx.1
      exact ⟨hlow.le, hx.2.trans (hbound _ (valid_cap_mark j i).2)⟩
  refine ⟨?_, hm.congr' (hReady.mono (fun _ h => h.2.1.symm)),?_⟩
  · filter_upwards [hReady, (dense_cusps_tendsto ng hn).eventually_ge_atTop 3] with g hr hg
    exact ⟨WP.V5.Spectral.SharpFirstMoment.positive_cusps_probability G g (ng g)
      (by unfold WP.Stable; omega) (by omega),hr.1⟩
  · intro v hv
    filter_upwards [hReady,hvar.eventually_lt_const hv] with g hg hv
    exact hg.2.2.trans_lt hv

include Slices MI Col in
/-- In the original compact positive mark band, a sufficiently large
fixed score prefix contains any prescribed finite number of actual
native cap candidates with arbitrarily high WP probability. -/
theorem native_subcubic_fixed_score_cap_shortfall (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgree A hc (labels g) W₀ hs)
    (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∀ᶠ g in atTop,
      wpProbability G g (ng g) {X |
        Fintype.card (NativeScoreCapCandidates A hc T (labels g) X R₀ (Ioc 1 2)) < k}
        ≤ ENNReal.ofReal η := by
  let d := (capMarkGammaLaw : Measure ℝ).real (Ioc (1:ℝ) 2)
  have hd : 0 < d := capMarkGammaLaw_Ioc_pos (by norm_num) (by norm_num)
  let q : ℝ := max (4*(k:ℝ)) (32/η)
  have hq : 0 < q := (div_pos (by norm_num) hη).trans_le (le_max_right _ _)
  let R₀ := Real.sqrt (q/d)
  have hr : 0 < R₀ := Real.sqrt_pos_of_pos (div_pos hq hd)
  have hR : R₀^2*d = q := by
    dsimp only [R₀]
    rw [Real.sq_sqrt (div_nonneg hq.le hd.le),div_mul_cancel₀ _ hd.ne']
  obtain ⟨hLp,hMean,hVar⟩ := native_subcubic_score_moment_bounds A hc T W₀ Slices MI Col ng labels
    hn hsub hLabels R₀ hr.le
  let Z (g : ℕ) (X : G.Moduli g (ng g) (fun _=>0)) :=
    (Fintype.card (NativeScoreCapCandidates A hc T (labels g) X R₀ (Ioc 1 2)):ℝ)
  let μ g := wpProbability G g (ng g)
  change Tendsto (fun g => ∫ X, Z g X ∂μ g) atTop (𝓝 (R₀^2*d)) at hMean
  change ∀ v : ℝ, R₀^2*d < v → ∀ᶠ g in atTop, variance (Z g) (μ g) < v at hVar
  rw [hR] at hMean hVar
  have hMeanEvent : ∀ᶠ g in atTop, 3*q/4 < ∫ X, Z g X ∂μ g :=
    hMean.eventually (Ioi_mem_nhds (show 3*q/4 < q by linarith))
  refine ⟨R₀,hr,?_⟩
  filter_upwards [hLp,hMeanEvent,hVar (2*q) (by linarith)] with g hLp hM hV
  let _ : IsProbabilityMeasure (μ g) := hLp.1
  have hCheb := meas_ge_le_variance_div_sq hLp.2 (show 0 < q/2 by positivity)
  refine (measure_mono ?_).trans (hCheb.trans ?_)
  · intro X hX
    change q/2 ≤ |Z g X - ∫ Y, Z g Y ∂μ g|
    have hx : Z g X ≤ (k:ℝ) := by
      dsimp only [Z]
      exact_mod_cast Nat.le_of_lt hX
    have hk : 4*(k:ℝ) ≤ q := le_max_left _ _
    rw [abs_of_nonpos (by linarith)]
    linarith
  · apply ENNReal.ofReal_le_ofReal
    have hV' : variance (Z g) (μ g) / (q/2)^2 ≤ (2*q) / (q/2)^2 :=
      div_le_div_of_nonneg_right hV.le (sq_nonneg _)
    refine hV'.trans ?_
    have hq' : 32/η ≤ q := le_max_right _ _
    have hqη : 32 ≤ q*η := by simpa only [mul_comm] using (div_le_iff₀ hη).mp hq'
    rw [show (2*q)/(q/2)^2 = 8/q by field_simp [hq.ne']; ring]
    exact (div_le_iff₀ hq).mpr (by linarith)

end Subcubic

end WP.V5.DenseCapCount
