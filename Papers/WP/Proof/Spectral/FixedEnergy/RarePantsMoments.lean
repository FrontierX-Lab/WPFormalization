import Papers.WP.Proof.Spectral.FixedEnergy.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingModelTails

/-! Actual Campbell integrals in the rare fixed physical windows of (16.7). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof
open WP.V5.Stage1.PantsEnergy WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Critical.DisjointPants WP.V5.Local
open Set MeasureTheory Filter Real
open scoped _root_.Topology ENNReal

private theorem real_normalized_nat_expectation {M : ℕ → Type*} [∀ g, MeasurableSpace (M g)]
    (μ : ∀ g, Measure (M g)) (N : ∀ g, M g → ℕ) (hN : ∀ᶠ g in atTop, Measurable (fun X => (N g X:ℝ≥0∞)))
    (s : ℕ → ℝ) (hs : ∀ᶠ g in atTop, 0 < s g) (A : ℝ) (hA : 0 ≤ A)
    (h : Tendsto (fun g => (∫⁻ X,(N g X:ℝ≥0∞) ∂μ g)/(ENNReal.ofReal (s g)))
      atTop (𝓝 (ENNReal.ofReal A))) :
    (∀ᶠ g in atTop, Integrable (fun X => (N g X:ℝ)) (μ g)) ∧
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/s g) atTop (𝓝 A) := by
  have hi : ∀ᶠ g in atTop, (∫⁻ X,(N g X:ℝ≥0∞) ∂μ g) ≠ ⊤ := by
    filter_upwards [h.eventually (gt_mem_nhds (ENNReal.ofReal_lt_top (r:=A)))] with g hg
    intro he
    have h' : (∫⁻ X,(N g X:ℝ≥0∞) ∂μ g)/ENNReal.ofReal (s g) < ⊤ := hg
    rw [he,ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at h'
    exact lt_irrefl _ h'
  refine ⟨?_,?_⟩
  · filter_upwards [hi,hN] with g hg hNg
    simpa only [ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hNg.aemeasurable hg
  · have hR := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h
    rw [ENNReal.toReal_ofReal hA] at hR
    apply hR.congr'
    filter_upwards [hs,hN] with g hg hNg
    have hNreal : Measurable (fun X => (N g X:ℝ)) :=
      by simpa only [ENNReal.toReal_natCast] using hNg.ennreal_toReal
    have hI : (∫ X,(N g X:ℝ) ∂μ g) = (∫⁻ X,(N g X:ℝ≥0∞) ∂μ g).toReal := by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _)) hNreal.aestronglyMeasurable]
      simp only [ENNReal.ofReal_natCast]
    change ((∫⁻ X,(N g X:ℝ≥0∞) ∂μ g)/ENNReal.ofReal (s g)).toReal = (∫ X,(N g X:ℝ) ∂μ g)/s g
    rw [ENNReal.toReal_div,ENNReal.toReal_ofReal hg.le,hI]

private theorem rare_scale_positive (n : ℕ → ℕ) (hn : Tendsto n atTop atTop) :
    ∀ᶠ g in atTop, 0 < ((n g:ℝ)^2/g) := by
  filter_upwards [hn.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with g hn hg
  exact div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))

/-- Exact fixed physical waist first moment in the rare regime. -/
theorem actual_rare_pants_waist_mean {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (L : ℝ) (hL : 0 ≤ L) :
    (∀ᶠ g in atTop, Integrable
      (fun X : G.Moduli g (n g) (fun _=>0) => (H.pantsCount X L:ℝ)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => (∫ X : G.Moduli g (n g) (fun _=>0), (H.pantsCount X L:ℝ)
      ∂wpProbability G g (n g))/((n g:ℝ)^2/g))
        atTop (𝓝 (∫ s in Ioc 0 L, sinh (s/2)/(8*Real.pi^2))) := by
  have hPos : 0 ≤ (∫ s in Ioc 0 L, sinh (s/2)/(8*Real.pi^2)) :=
    setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs.1.le (by norm_num))) (by positivity))
  exact real_normalized_nat_expectation (fun g => wpProbability G g (n g)) (fun g X => H.pantsCount X L)
    (Eventually.of_forall fun _ => (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (H.measurable_pantsCount L))
    (fun g => (n g:ℝ)^2/g) (rare_scale_positive n hn) _ hPos
    (sublinear_pants_waist_mean T MI n hn (rare_cusp_density id n tendsto_id hRare) L hL)

/-- The literal first Campbell moment at a fixed physical deficit in the
rare regime, with eventual integrability and exact density normalization. -/
theorem actual_rare_pants_expected_count {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (F : ActualFunnelFamily) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    (∀ᶠ g in atTop, Integrable (fun X : G.Moduli g (n g) (fun _=>0) =>
      (pantsEnergyCount H X (1/4-t):ℝ)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => (∫ X : G.Moduli g (n g) (fun _=>0), (pantsEnergyCount H X (1/4-t):ℝ)
      ∂wpProbability G g (n g))/((n g:ℝ)^2/g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) := by
  let e : ActualOperator.LowEnergy := ⟨1/4-t,sub_nonneg.mpr htq.le,sub_lt_self _ ht⟩
  let L : ℝ := energyHomeomorph.symm e
  have hL : 0 ≤ L := (energyHomeomorph.symm e).property
  have hd (g : ℕ) (X : G.Moduli g (n g) (fun _=>0)) :
      pantsEnergyCount H X (1/4-t) = H.pantsCount X L := by
    exact_mod_cast ((pantsEnergyPointMeasure_count H X e).symm.trans (pantsEnergyPointMeasure_prefix H X e))
  have hPos : 0 ≤ (∫ s in Ioc 0 L, sinh (s/2)/(8*Real.pi^2)) :=
    setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs.1.le (by norm_num))) (by positivity))
  have hEq := fixed_energy_deficit_prefix_mass F t ht htq
  change (fixedEnergyLimitMeasure F (Iic e)).toReal = _ at hEq
  rw [fixedEnergyLimitMeasure_prefix,ENNReal.toReal_ofReal hPos] at hEq
  have h := actual_rare_pants_waist_mean T MI n hn hRare L hL
  simpa only [hd,hEq] using h

/-- The ordered disjoint pair contribution in the same actual fixed
physical window is of order c⁴. -/
theorem actual_rare_disjoint_pants_pair_bound {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    let L := edgeWaistCutoff t 1
    let N g (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X L (fun _ : Fin 2 => Icc 0 L)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop,
      Integrable (fun X => (N g X:ℝ)) (wpProbability G g (n g)) ∧
      (∫ X, (N g X:ℝ) ∂wpProbability G g (n g)) ≤ C*((n g:ℝ)^2/g)^2 := by
  let L := edgeWaistCutoff t 1
  have ht' : t*(1:ℝ)^2 < 1/4 := by simpa only [one_pow,mul_one] using htq
  have hL : 0 ≤ L := (actual_waist_threshold_exact t 1 ht one_pos ht').1.le
  let I (_ : Fin 2) := Icc 0 L
  let N g (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X L I
  let s (g : ℕ) := (n g:ℝ)^2/g
  let A := ∏ i : Fin 2, ∫ x in I i,sinh (x/2)/(8*Real.pi^2)
  have hA : 0 ≤ A :=
    Finset.prod_nonneg fun i _ => setIntegral_nonneg measurableSet_Icc (fun x hx =>
      div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hx.1 (by norm_num))) (by positivity))
  have hlim := sublinear_disjoint_waist_moments T MI n hn (rare_cusp_density id n tendsto_id hRare)
    2 I (fun _ => measurableSet_Icc) L hL (fun _ => Subset.rfl)
  have hMeas : ∀ᶠ g in atTop, Measurable (fun X => (N g X:ℝ≥0∞)) := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with g hg
    exact windowCount_measurable T MI hg (by decide : 0 < (2:ℕ)) L I (fun _ => measurableSet_Icc) (fun _ => Subset.rfl)
  have hs := rare_scale_positive n hn
  obtain ⟨hI,hT⟩ := real_normalized_nat_expectation (fun g => wpProbability G g (n g)) N hMeas
    (fun g => (s g)^2) (hs.mono fun _ hg => sq_pos_of_pos hg) A hA hlim
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [hI,hT.eventually (gt_mem_nhds (lt_add_one A)),hs] with g hI hT hg
  exact ⟨hI,((div_le_iff₀ (sq_pos_of_pos hg)).mp hT.le)⟩

/-- An original disjoint two-cusp catalogue is dominated by the full
physical count and its ordered pairs by the genuine disjoint WP window. -/
theorem retained_physical_count_le_full_and_disjoint_window
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (C : Finset (H.Primitive g n X))
    (t : ℝ) (ht : 0<t) (htq : t<1/4)
    (hCusp : ∀ γ∈C.filter (fun γ => t≤1/4-modelEnergy (H.length γ)),
      ∃ U : Finset (Fin n), H.planarSide γ=some U ∧ U.card=2)
    (hDis : ∀ γ∈C.filter (fun γ => t≤1/4-modelEnergy (H.length γ)),
      ∀ d∈C.filter (fun d => t≤1/4-modelEnergy (H.length d)), γ≠d → T.disjoint γ d) :
    let Z := retainedPantsPhysicalCount H C t
    let L := edgeWaistCutoff t 1
    Z≤pantsEnergyCount H X (1/4-t) ∧
      Z.descFactorial 2≤windowCount T X L (fun _ : Fin 2 => Icc 0 L) := by
  classical
  let Z := retainedPantsPhysicalCount H C t
  let L := edgeWaistCutoff t 1
  let Cₜ := C.filter (fun γ => t≤1/4-modelEnergy (H.length γ))
  let γ (i : Fin Z) : H.Primitive g n X := (Cₜ.equivFin.symm i).val
  have hMem (i : Fin Z) : γ i∈Cₜ := (Cₜ.equivFin.symm i).property
  have hInject : Function.Injective γ := fun _ _ h => Cₜ.equivFin.symm.injective (Subtype.ext h)
  have ht' : t*(1:ℝ)^2<1/4 := by simpa only [one_pow,mul_one] using htq
  have hShort (i : Fin Z) : modelEnergy (H.length (γ i))≤1/4-t*(1:ℝ)^2 := by
    have h := (Finset.mem_filter.mp (hMem i)).2
    simpa only [one_pow,mul_one] using (show modelEnergy (H.length (γ i))≤1/4-t by linarith only [h])
  simpa only [one_pow,mul_one] using retained_window_count_bounds T X t 1 ht one_pos ht'
    2 Z γ hInject hShort (fun i => hCusp (γ i) (hMem i))
    (fun i j hij => hDis (γ i) (hMem i) (γ j) (hMem j) (fun h => hij (hInject h)))

/-- The two fixed-window moments of the retained catalogue follow from
literal Campbell integrals and the remaining expected physical discard. -/
theorem wp_retained_rare_pants_moments_of_expected_discard
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
    (F : ActualFunnelFamily) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4)
    (C : ∀ g (X : G.Moduli g (n g) (fun _=>0)), Finset (H.Primitive g (n g) X))
    (hMeas : ∀ᶠ g in atTop, Measurable (fun X => retainedPantsPhysicalCount H (C g X) t))
    (hCatalog : ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _=>0)),
      let Cₜ := (C g X).filter (fun γ => t ≤ 1/4-modelEnergy (H.length γ))
      (∀ γ ∈ Cₜ, ∃ U : Finset (Fin (n g)), H.planarSide γ = some U ∧ U.card=2) ∧
      (∀ γ∈Cₜ, ∀ d∈Cₜ, γ≠d → T.disjoint γ d))
    (hDiscard : Tendsto (fun g => (∫ X : G.Moduli g (n g) (fun _=>0),
      ((pantsEnergyCount H X (1/4-t)-retainedPantsPhysicalCount H (C g X) t : ℕ):ℝ)
      ∂wpProbability G g (n g))/((n g:ℝ)^2/g)) atTop (𝓝 0)) :
    let Z g (X : G.Moduli g (n g) (fun _=>0)) := retainedPantsPhysicalCount H (C g X) t
    (∀ᶠ g in atTop, Integrable (fun X => (Z g X:ℝ)) (wpProbability G g (n g)) ∧
        Integrable (fun X => ((Z g X).descFactorial 2:ℝ)) (wpProbability G g (n g))) ∧
    Tendsto (fun g => (∫ X,(Z g X:ℝ) ∂wpProbability G g (n g))/((n g:ℝ)^2/g))
      atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (∫ X,((Z g X).descFactorial 2:ℝ) ∂wpProbability G g (n g))/((n g:ℝ)^2/g)) atTop (𝓝 0) := by
  classical
  let μ g := wpProbability G g (n g)
  let Z g (X : G.Moduli g (n g) (fun _=>0)) := retainedPantsPhysicalCount H (C g X) t
  let Y g (X : G.Moduli g (n g) (fun _=>0)) := pantsEnergyCount H X (1/4-t)
  let L := edgeWaistCutoff t 1
  let Pair g (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X L (fun _ : Fin 2 => Icc 0 L)
  let s (g : ℕ) := (n g:ℝ)^2/g
  let N g (X : G.Moduli g (n g) (fun _=>0)) := (Z g X).descFactorial 2
  have hDom : ∀ᶠ g in atTop, ∀ X, Z g X ≤ Y g X ∧ N g X ≤ Pair g X := by
    filter_upwards [hCatalog] with g hg X
    exact retained_physical_count_le_full_and_disjoint_window T X (C g X) t ht htq
      (hg X).1 (hg X).2
  obtain ⟨hYI,hY⟩ := actual_rare_pants_expected_count T MI F n hn hRare t ht htq
  obtain ⟨K,hK,hPair⟩ := actual_rare_disjoint_pants_pair_bound T MI n hn hRare t ht htq
  have hI : ∀ᶠ g in atTop, Integrable (fun X => (Z g X:ℝ)) (μ g) ∧
      Integrable (fun X => (N g X:ℝ)) (μ g) := by
    filter_upwards [hYI,hPair,hDom,hMeas] with g hYI hPair hg hM
    have hZMeas : Measurable (fun X => (Z g X:ℝ)) := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hM
    have hNMeas : Measurable (fun X => (N g X:ℝ)) :=
      (measurable_of_countable (fun k : ℕ => (k.descFactorial 2:ℝ))).comp hM
    refine ⟨hYI.mono' hZMeas.aestronglyMeasurable (Eventually.of_forall fun X => ?_),
      hPair.1.mono' hNMeas.aestronglyMeasurable (Eventually.of_forall fun X => ?_)⟩
    · rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hg X).1
    · rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (hg X).2
  refine ⟨hI,?_,?_⟩
  · have h := hY.sub hDiscard
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hI,hYI,hDom] with g hI hYI hDom
    have he : (fun X => ((Y g X-Z g X:ℕ):ℝ)) = fun X => (Y g X:ℝ)-(Z g X:ℝ) :=
      funext fun X => Nat.cast_sub (hDom X).1
    change (∫ X,(Y g X:ℝ) ∂μ g)/s g -
      (∫ X,((Y g X-Z g X:ℕ):ℝ) ∂μ g)/s g = (∫ X,(Z g X:ℝ) ∂μ g)/s g
    rw [he,integral_sub hYI hI.1]
    ring
  · have hs : Tendsto s atTop (𝓝 0) := by
      have h := hRare.pow 2
      rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
      apply h.congr
      intro g
      dsimp only [s]
      rw [div_pow,sq_sqrt (Nat.cast_nonneg g)]
    have hz : Tendsto (fun g => K*s g) atTop (𝓝 0) := by
      simpa only [mul_zero] using hs.const_mul K
    refine squeeze_zero' (Eventually.of_forall fun g => div_nonneg
      (integral_nonneg (fun _ => Nat.cast_nonneg _)) (by positivity)) ?_ hz
    filter_upwards [hPair,hDom,hI,rare_scale_positive n hn] with g hp hd hi hsg
    have hpI : Integrable (fun X => (Pair g X:ℝ)) (μ g) := hp.1
    have hm := integral_mono hi.2 hpI (fun X => (Nat.cast_le (α:=ℝ)).mpr (hd X).2)
    have hb : (∫ X,(N g X:ℝ) ∂μ g) ≤ K*(s g)^2 := hm.trans hp.2
    apply (div_le_iff₀ hsg).mpr
    exact hb.trans_eq (by ring)

end WP.V5.Stage1.FixedEnergy
