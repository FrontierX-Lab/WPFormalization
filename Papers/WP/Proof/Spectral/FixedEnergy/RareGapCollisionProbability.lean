import Papers.WP.Proof.Spectral.FixedEnergy.RareGapCollisionBudget
import Papers.WP.Proof.Spectral.FixedEnergy.RareGapProbability
import Papers.WP.Proof.Spectral.FixedEnergy.RarePantsMoments
import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistMean
import Papers.WP.Proof.Spectral.FixedEnergy.PantsMomentDecomposition
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The fixed-radius discard needed at (16.7) follows from actual collision
means, with no measurable choice of the surviving individual cuffs. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreSL WP.V5.Local.BorderedWP WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PantsEnergy
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral WP.V5.Spectral.CriticalMeanProof WP.V5.Spectral.NativeFullAssembly
open WP.V5.Spectral.HeckeProfileProof WP.V5.Spectral.HeckeTailMomentProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Critical.DisjointPants
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter Real Asymptotics
open scoped UpperHalfPlane ENNReal _root_.Topology

private theorem fixed_actual_model_pair_count_equiv {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (L : ℝ) :
    windowCount T X L (fun _ : Fin 2 => Ioc 0 L) = windowCount T X L (fun _ : Fin 2 => Icc 0 L) := by
  unfold windowCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro q
  constructor
  · intro h i
    exact ⟨(H.length_pos _).le,(h i).2⟩
  · intro h i
    exact ⟨H.length_pos _,(h i).2⟩

private theorem model_pants_count_le_one_plus_pairs (n d j : ℕ) (h : n^2 = n+d+j) :
    n ≤ 1+d+j := by
  by_cases hn : n ≤ 1
  · omega
  · have h₀ : n ≤ n*n-n := by
      have h₁ : 2*n ≤ n*n := Nat.mul_le_mul_right n (show 2 ≤ n by omega)
      omega
    have hh : n*n-n = d+j := by rw [← pow_two,h]; omega
    omega

private theorem small_waist_model_mass (FF : ActualFunnelFamily) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ (∫ s in Ioc 0 d, sinh (s/2)/(8*Real.pi^2)) < ε := by
  let m (d : ℝ) := edgeIntensityConstant*(2*(cosh (d/2)-1))
  have hC : Continuous m := by fun_prop
  have hZero : m 0 = 0 := by simp [m]
  obtain ⟨δ,hδ,hM⟩ := Metric.continuousAt_iff.mp (show ContinuousAt m 0 from hC.continuousAt) ε hε
  let d := δ/2
  have hd : 0 < d := by dsimp only [d]; positivity
  let d₀ : NNReal := ⟨d,hd.le⟩
  let e := energyHomeomorph d₀
  have hA := fixedEnergyLimitMeasure_prefix FF e
  have hB := fixed_energy_prefix_mass_eq FF e
  have he : (energyHomeomorph.symm e : ℝ) = d := by simp only [e,Homeomorph.symm_apply_apply]; rfl
  rw [he] at hA hB
  rw [hA,ENNReal.toReal_ofReal] at hB
  · refine ⟨d,hd,?_⟩
    rw [hB]
    have hDist : dist d 0 < δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hd]; dsimp only [d]; linarith
    have hm := hM hDist
    rw [hZero,Real.dist_eq,sub_zero] at hm
    exact (le_abs_self _).trans_lt hm
  · exact setIntegral_nonneg measurableSet_Ioc (fun s hs =>
      div_nonneg (sinh_nonneg_iff.mpr (div_nonneg hs.1.le (by norm_num))) (by positivity))

/-- Sharp physical rare-gap lower limit on the original WP law. The
previously proved fixed-carrier expectation bounds control the exceptional
geometry relative to c². -/
theorem wp_actual_rare_gap_lower_from_fixed_collision_moments
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (β : ∀ g (Y : G.Moduli g (n g) (fun _=>0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (β g) W hs)
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    ∀ q < edgeIntensityConstant*edgeProfileTailLength t, ∀ᶠ g in atTop,
      q < (wpProbability G g (n g)).real {X | t ≤ 1/4-sourceActualGap W hG g (n g) X}/((n g:ℝ)^2/g) := by
  intro q hq
  let κ := edgeIntensityConstant
  have hκ : 0 < κ := by dsimp only [κ,edgeIntensityConstant]; positivity
  have hHt := actual_edge_tail_exact t ht htq
  have hB : max 0 (q/κ) < edgeProfileTailLength t :=
    max_lt hHt.1 ((div_lt_iff₀ hκ).mpr (by dsimp only [κ]; linarith only [hq]))
  obtain ⟨y,hy,hyt⟩ := exists_between hB
  have hy₀ : 0 < y := (le_max_left _ _).trans_lt hy
  let b := edgeProfile y
  have htb : t < b := by
    rw [← hHt.2.1]
    exact edgeProfile_strictAntiOn hy₀.le hHt.1.le hyt
  have hb : b < 1/4 := by
    rw [← edgeProfile_at_zero]
    exact edgeProfile_strictAntiOn (mem_Ici.mpr le_rfl) hy₀.le hy₀
  have hb₀ := ht.trans htb
  have hHb := actual_edge_tail_exact b hb₀ hb
  have hY : edgeProfileTailLength b = y := edgeProfile_strictAntiOn.injOn hHb.1.le hy₀.le hHb.2.1
  let a := κ*edgeProfileTailLength b
  have ha : q < a := by dsimp only [a]; rw [hY,mul_comm]; exact (div_lt_iff₀ hκ).mp ((le_max_right _ _).trans_lt hy)
  obtain ⟨d,hd,hdMass⟩ := small_waist_model_mass FF ((a-q)/2) (by linarith)
  obtain ⟨L,hL,hTrial⟩ := wp_fixed_rare_gap_when_collision_budget_lt_one A B W D T AC Cuts hG Q FF hs03 n hn β
    t b d ht htb hb hd
  let S := edgeWaistCutoff b 1
  have hb' : b*(1:ℝ)^2 < 1/4 := by simpa only [one_pow,mul_one] using hb
  have hS : 0 ≤ S := (WP.V5.Spectral.HeckeScalarProof.actual_waist_threshold_exact b 1 hb₀ one_pos hb').1.le
  let μ g := wpProbability G g (n g)
  let s (g : ℕ) := (n g:ℝ)^2/g
  let Z g (X : G.Moduli g (n g) (fun _=>0)) := pantsEnergyCount H X (1/4-b)
  let U g (X : G.Moduli g (n g) (fun _=>0)) := H.pantsCount X d
  let V g (X : G.Moduli g (n g) (fun _=>0)) := pantsCollisionDeletionMajorant A.ambient T AC X (β g) L
  let J g (X : G.Moduli g (n g) (fun _=>0)) := Nat.card (IntersectingPantsPair T X S)
  let K g (X : G.Moduli g (n g) (fun _=>0)) := windowCount T X S (fun _ : Fin 2 => Icc 0 S)
  let E g := {X : G.Moduli g (n g) (fun _=>0) | t ≤ 1/4-sourceActualGap W hG g (n g) X}
  let M := ∫ s in Ioc 0 d, sinh (s/2)/(8*Real.pi^2)
  have hQ : ∀ᶠ g in atTop, 0 < s g := by
    filter_upwards [hn.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with g hg hgg
    exact div_pos (sq_pos_of_pos (Nat.cast_pos.mpr (by omega))) (Nat.cast_pos.mpr (by omega))
  have hsZero : Tendsto s atTop (𝓝 0) := by
    have h := hRare.pow 2
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    refine h.congr (fun g => ?_)
    dsimp only [s]
    rw [div_pow,sq_sqrt (Nat.cast_nonneg g)]
  obtain ⟨hZI,hZ⟩ := actual_rare_pants_expected_count T MI FF n hn hRare b hb₀ hb
  obtain ⟨hUI,hU⟩ := actual_rare_pants_waist_mean T MI n hn hRare d hd.le
  obtain ⟨C,hC,hK⟩ := actual_rare_disjoint_pants_pair_bound T MI n hn hRare b hb₀ hb
  obtain ⟨hVfin,hVrate⟩ := sublinear_pants_collision_deletion_majorant_isLittleO A.ambient T AC W D.slices
    id n tendsto_id hn (rare_cusp_density id n tendsto_id hRare) β hLabels L hL
  obtain ⟨hJfin,hJrate⟩ := sublinear_intersecting_pants_expected_count_isLittleO A.ambient T AC Cuts W D.slices
    BG id n tendsto_id hn (rare_cusp_density id n tendsto_id hRare) β hLabels S hS
  have hJK : ∀ᶠ g in atTop,
      MeasurableSet (E g) ∧ Integrable (fun X => (V g X).toReal) (μ g) ∧
      Integrable (fun X => (J g X:ℝ)) (μ g) ∧
      ((∫ X,(V g X).toReal ∂μ g) = (∫⁻ X,V g X ∂μ g).toReal) ∧
      ((∫ X,(J g X:ℝ) ∂μ g) = (∫⁻ X,(J g X:ℝ≥0∞) ∂μ g).toReal) := by
    filter_upwards [hVfin,hJfin,eventually_ge_atTop (3:ℕ),hn.eventually_ge_atTop 1] with g hV hJ hg hng
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hE := (physical_prefix_eq_actual_gap_event W hG Q hs (by omega) t ht).1
    have hVm : Measurable (V g) := pantsCollisionDeletionMajorant_measurable A.ambient T AC (β g) W D.slices
      hg hs (hLabels g hs) L
    have hJm : Measurable (fun X => (J g X:ℝ≥0∞)) := (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp
      (intersecting_pants_pair_count_measurable A.ambient T AC MI (by omega) S)
    refine ⟨measurableSet_le measurable_const hE,integrable_toReal_of_lintegral_ne_top hVm.aemeasurable hV,?_,?_,?_⟩
    · simpa only [μ,id_eq,ENNReal.toReal_natCast] using integrable_toReal_of_lintegral_ne_top hJm.aemeasurable hJ
    · exact integral_toReal hVm.aemeasurable (Eventually.of_forall fun X =>
        (pantsCollisionDeletionMajorant_ne_top A.ambient T AC X (β g) L).lt_top)
    · simpa only [ENNReal.toReal_natCast] using integral_toReal hJm.aemeasurable (Eventually.of_forall fun _ => ENNReal.natCast_lt_top _)
  have hV : Tendsto (fun g => (∫ X,(V g X).toReal ∂μ g)/s g) atTop (𝓝 0) := by
    refine hVrate.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hJK] with g hg
    exact congrArg (fun m => m/s g) hg.2.2.2.1.symm
  have hJ : Tendsto (fun g => (∫ X,(J g X:ℝ) ∂μ g)/s g) atTop (𝓝 0) := by
    refine hJrate.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [hJK] with g hg
    exact congrArg (fun m => m/s g) hg.2.2.2.2.symm
  have hKlim : Tendsto (fun g => (∫ X,(K g X:ℝ) ∂μ g)/s g) atTop (𝓝 0) := by
    have hT : Tendsto (fun g => C*s g) atTop (𝓝 0) := by simpa only [mul_zero] using hsZero.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun g => div_nonneg
      (integral_nonneg (fun _ => Nat.cast_nonneg _)) (by positivity)) ?_ hT
    filter_upwards [hQ,hK] with g hg hK
    apply (div_le_iff₀ hg).mpr
    exact hK.2.trans_eq (by ring)
  have hEbound : ∀ᶠ g in atTop,
      (∫ X,(Z g X:ℝ) ∂μ g) ≤ (μ g).real (E g) + (∫ X,(U g X:ℝ) ∂μ g) +
        (∫ X,(V g X).toReal ∂μ g)+(∫ X,(K g X:ℝ) ∂μ g)+(∫ X,(J g X:ℝ) ∂μ g) := by
    filter_upwards [hTrial,hZI,hUI,hK,hJK] with g hTrial hZI hUI hK hD
    have hPoint (X : G.Moduli g (n g) (fun _=>0)) :
        (Z g X:ℝ) ≤ (E g).indicator (fun _ => (1:ℝ)) X + (U g X:ℝ)+(V g X).toReal+
          (K g X:ℝ)+(J g X:ℝ) := by
      by_cases hZ : 0 < Z g X
      · have he : Z g X = H.pantsCount X S := fixed_deficit_count_eq_waist_count X b hb₀ hb
        have hCount : Z g X ≤ 1+K g X+J g X := by
          apply model_pants_count_le_one_plus_pairs
          rw [he,pants_waist_count_sq_decomposition A.ambient T AC X S,fixed_actual_model_pair_count_equiv T X S]
        have hOne : 1 ≤ (E g).indicator (fun _ => (1:ℝ)) X + (U g X:ℝ)+(V g X).toReal := by
          by_cases hE : X ∈ E g
          · rw [indicator_of_mem hE]
            linarith only [Nat.cast_nonneg (α:=ℝ) (U g X),ENNReal.toReal_nonneg (a:=V g X)]
          · rw [indicator_of_notMem hE,zero_add]
            by_cases hU : U g X = 0
            · have hV : 1 ≤ V g X := le_of_not_gt (fun h => hE (hTrial X hZ hU h))
              have hV' := ENNReal.toReal_mono (pantsCollisionDeletionMajorant_ne_top A.ambient T AC X (β g) L) hV
              rw [ENNReal.toReal_one] at hV'
              exact hV'.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
            · have hU' : 1 ≤ (U g X:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hU)
              linarith only [hU',ENNReal.toReal_nonneg (a:=V g X)]
        have hCount' : (Z g X:ℝ) ≤ 1+(K g X:ℝ)+(J g X:ℝ) := by exact_mod_cast hCount
        linarith only [hOne,hCount']
      · have hZ₀ : Z g X = 0 := by omega
        rw [hZ₀,Nat.cast_zero]
        have hInd : 0 ≤ (E g).indicator (fun _ => (1:ℝ)) X :=
          indicator_nonneg (fun _ _ => zero_le_one) _
        linarith only [hInd,Nat.cast_nonneg (α:=ℝ) (U g X),ENNReal.toReal_nonneg (a:=V g X),
          Nat.cast_nonneg (α:=ℝ) (K g X),Nat.cast_nonneg (α:=ℝ) (J g X)]
    let : IsFiniteMeasure (μ g) := WP.RandomGeometry.wpProbability_isFinite G g (n g)
    have hE := (integrable_const (μ := μ g) (1:ℝ)).indicator hD.1
    have hEmean : (∫ X,(E g).indicator (fun _ => (1:ℝ)) X ∂μ g) = (μ g).real (E g) :=
      integral_indicator_one (μ:=μ g) hD.1
    have hInt := integral_mono hZI ((((hE.add hUI).add hD.2.1).add hK.1).add hD.2.2.1) hPoint
    change (∫ X,(Z g X:ℝ) ∂μ g) ≤
      ∫ X,(E g).indicator (fun _ => (1:ℝ)) X+(U g X:ℝ)+(V g X).toReal+(K g X:ℝ)+(J g X:ℝ) ∂μ g at hInt
    rw [integral_add (f := fun X => (E g).indicator (fun _ => (1:ℝ)) X+(U g X:ℝ)+(V g X).toReal+(K g X:ℝ))
        (((hE.add hUI).add hD.2.1).add hK.1) hD.2.2.1,
      integral_add (f := fun X => (E g).indicator (fun _ => (1:ℝ)) X+(U g X:ℝ)+(V g X).toReal)
        ((hE.add hUI).add hD.2.1) hK.1,
      integral_add (f := fun X => (E g).indicator (fun _ => (1:ℝ)) X+(U g X:ℝ))
        (hE.add hUI) hD.2.1,
      integral_add hE hUI,hEmean] at hInt
    exact hInt
  have hLim : Tendsto (fun g => (∫ X,(Z g X:ℝ) ∂μ g)/s g-(∫ X,(U g X:ℝ) ∂μ g)/s g-
      (∫ X,(V g X).toReal ∂μ g)/s g-(∫ X,(K g X:ℝ) ∂μ g)/s g-(∫ X,(J g X:ℝ) ∂μ g)/s g)
      atTop (𝓝 (a-M)) := by
    simpa only [sub_zero] using ((((hZ.sub hU).sub hV).sub hKlim).sub hJ)
  have hGap : q < a-M := by dsimp only [M] at *; linarith only [ha,hdMass]
  filter_upwards [hLim.eventually (lt_mem_nhds hGap),hEbound,hQ] with g hg hb hs
  apply hg.trans_le
  have h := div_le_div_of_nonneg_right hb hs.le
  simp only [add_div] at h
  change (∫ X,(Z g X:ℝ) ∂μ g)/s g-(∫ X,(U g X:ℝ) ∂μ g)/s g-
    (∫ X,(V g X).toReal ∂μ g)/s g-(∫ X,(K g X:ℝ) ∂μ g)/s g-(∫ X,(J g X:ℝ) ∂μ g)/s g ≤
      (μ g).real (E g)/s g
  linarith only [h]

/-- All of (16.7) on the original Weil–Petersson spectrum using the actual
fixed-radius collision and crossing means. -/
theorem wp_actual_rare_gap_from_fixed_collision_moments
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (β : ∀ g (Y : G.Moduli g (n g) (fun _=>0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g (n g) Y).surface).group)
    (hLabels : ∀ g hs, SourceLabelsAgree A.ambient AC.complete_domain (β g) W hs)
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    let μ g := wpProbability G g (n g)
    let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) :=
  wp_actual_rare_gap_probability_and_single_mode_of_lower_limit W hG Q D S R F BG J PC b n hn hRare t ht htq
    (wp_actual_rare_gap_lower_from_fixed_collision_moments A B W D T AC Cuts MI hG Q FF hs03 n hn hRare
      β hLabels BGCut t ht htq)

/-- Original fixed physical rare-gap law with the source cusp numbering
supplied by its actual canonical peripheral system. -/
theorem wp_actual_rare_gap_from_original_source
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (S : SpectralGeometry H) (R : HuangSpectralRealization G H A S)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (F : SchulzeExact.NormalSourceFamily) (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) (b : HuangBump)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (hRare : Tendsto (fun g => (n g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0))
    (BGCut : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (t : ℝ) (ht : 0 < t) (htq : t < 1/4) :
    let μ g := wpProbability G g (n g)
    let Y g (X : G.Moduli g (n g) (fun _=>0)) := 1/4-sourceActualGap W hG g (n g) X
    let N g := sourcePositiveCountNat W hG Q g (n g) (1/4-t) (sub_lt_self _ ht)
    let s g := (n g:ℝ)^2/g
    Tendsto (fun g => (∫ X,(N g X:ℝ) ∂μ g)/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X}/(s g)) atTop (𝓝 (edgeIntensityConstant*edgeProfileTailLength t)) ∧
    Tendsto (fun g => (μ g).real {X | t ≤ Y g X ∧ N g X=1}/(μ g).real {X | t ≤ Y g X}) atTop (𝓝 1) := by
  let m (g : ℕ) := if 3 ≤ g then n g else max 3 (n g)
  have hEq : m =ᶠ[atTop] n := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with g hg
    simp only [m,ite_eq_left hg]
  have hS (g : ℕ) : WP.Stable g (m g) := by
    by_cases hg : 3 ≤ g
    · simp only [m,ite_eq_left hg,WP.Stable]
      omega
    · simp only [m,ite_eq_right hg,WP.Stable]
      have h := le_max_left 3 (n g)
      omega
  have hm : Tendsto m atTop atTop := hn.congr' hEq.symm
  have hRare' : Tendsto (fun g => (m g:ℝ)/sqrt (g:ℝ)) atTop (𝓝 0) :=
    hRare.congr' (hEq.symm.mono fun g hg => congrArg (fun k : ℕ => (k:ℝ)/sqrt (g:ℝ)) hg)
  choose β hβ using fun g => WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A.ambient AC.complete_domain W
    g (m g) (hS g)
  have h := wp_actual_rare_gap_from_fixed_collision_moments A B W D T AC Cuts MI hG Q S R FF hs03
    F BG J PC b m hm hRare' β (fun g _ => hβ g) BGCut t ht htq
  refine ⟨h.1.congr' ?_,h.2.1.congr' ?_,h.2.2.congr' ?_⟩
  all_goals
    filter_upwards [hEq] with g hg
    change m g = n g at hg
    try dsimp only
    rw [hg]

end WP.V5.Stage1.FixedEnergy
