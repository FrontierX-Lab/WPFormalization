import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPBoundedMovingCount
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeModelMean
import Papers.WP.Proof.Spectral.ActualMovingTests.FullRegime

/-! The probability implication (K.18) on the original WP spectral and
model counts, conditional on the actual moving-radius geometric good event. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

theorem original_moving_log_waist_regime (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop) :
    (∀ᶠ g in atTop, 0 < cuspScale g (n g)) ∧
      (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)) :=
  ⟨WP.V5.Spectral.ActualMovingTests.full_moving_scale_positive n hclog,
    WP.V5.Spectral.ActualMovingTests.full_moving_log_small n hc hclog⟩

theorem moving_waist_cutoff_le_log_eventually (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hPos : ∀ᶠ g in atTop, 0 < cuspScale g (n g))
    (hlog : (fun g : ℕ => Real.log (1/cuspScale g (n g))) =o[atTop] (fun g => Real.log (g:ℝ)))
    (a : ℝ) (ha : 0 < a) :
    ∀ᶠ g in atTop, edgeWaistCutoff a (cuspScale g (n g)) ≤ Real.log g := by
  let c (g : ℕ) := cuspScale g (n g)
  let L (g : ℕ) := Real.log (g : ℝ)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hc' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hPos
  have hErr := ((actual_waist_cutoff_log_asymptotic a ha).comp hc').eventually
    (gt_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [hErr,hlog.def (by norm_num : (0:ℝ)<1/8),hL.eventually (eventually_ge_atTop 1),
    hL.eventually (eventually_ge_atTop (2*(1-2*Real.log a)))] with g hErr hLog hL hBig
  change ‖Real.log (1/c g)‖ ≤ (1/8)*‖L g‖ at hLog
  have hLog' : Real.log (1/c g) ≤ (1/8)*L g :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans hL)] using hLog)
  change edgeWaistCutoff a (c g) - (4*Real.log (1/c g)-2*Real.log a) < 1 at hErr
  linarith only [hErr,hLog',hBig]

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- Exact (K.18) given the genuine original all-leaves good event at
`R'=R+ℓ+1`. The moving cutoff range and the tightness of the full model count
are consequences of the actual model law. The remaining geometric premise
requires the original indexed native cut, including compatibility of the
chosen lifts, with exceptional measure tending to zero. -/
theorem wp_moving_count_probability_of_original_good_event
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain) (MI : MirzakhaniIntegration G H T)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a η : ℝ) (ha : 0 < a) (hη : 0 < η)
    (hGeometry : ∃ E : ∀ g, Set (G.Moduli g (n g) (fun _ => 0)),
      Tendsto (fun g => wpProbability G g (n g) (E g)) atTop (𝓝 0) ∧
      ∀ᶠ g in atTop,
        let c := cuspScale g (n g)
        ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)), X ∉ E g →
        let k := pantsEnergyCount H X (1/4-(a+η)*c^2)
        ∃ (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X),
          ∃ hκ : T.orbitMem o X κ, ∃ leaf : Fin k → Fin (T.cut o).components,
          (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
          (∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-(a+η)*c^2) ∧
          let B₀ := A.model g (n g) X
          let hc₀ := AC.complete_domain g (n g) X
          let l := sourceLift W g (n g) hs X
          let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
          ∀ (z : Fin k → ℍ), (∀ i,z i ∈ cutOpen l.group F) →
          (∀ i, sourceImage B₀ hc₀ l F (z i) =
            ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
          Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c))) :
    Tendsto (fun g => wpProbability G g (n g) {X |
      (pantsEnergyCount H X (1/4-(a+η)*(cuspScale g (n g))^2):ℝ≥0∞) ≤
      sourcePositiveCount W hG Q g (n g) (1/4-a*(cuspScale g (n g))^2) X}) atTop (𝓝 1) := by
  let c (g : ℕ) := cuspScale g (n g)
  let b (g : ℕ) := 1/4-(a+η)*c g^2
  let t (g : ℕ) := 1/4-a*c g^2
  let Z (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) := pantsEnergyCount H X (b g)
  let Bad (g : ℕ) : Set (G.Moduli g (n g) (fun _ => 0)) :=
    {X | ¬ (Z g X:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (t g) X}
  have hA : 0 < a+η := add_pos ha hη
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hWaist := moving_waist_cutoff_le_log_eventually n hc hPos hLog (a+η) hA
  have hTail := moving_edge_full_model_count_tail T MI n hc hPos hLog (a+η) hA
  have htend := (hc.pow 2).const_mul (a+η)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at htend
  have hSmall : ∀ᶠ g in atTop, (a+η)*c g^2 < 1/4 := htend.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨E,hE,hGeometry⟩ := hGeometry
  have hBad : Tendsto (fun g => wpProbability G g (n g) (Bad g)) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    by_cases hTop : ε = ⊤
    · exact Eventually.of_forall (fun _ => hTop ▸ le_top)
    let δ : ℝ := ε.toReal/2
    have hδ : 0 < δ := div_pos (ENNReal.toReal_pos hε.ne' hTop) (by norm_num)
    let C : ℝ := edgeIntensityConstant/(a+η)+1
    obtain ⟨K,hK⟩ := exists_nat_gt (max 0 (C/δ))
    have hKpos : 0 < (K:ℝ) := (le_max_left _ _).trans_lt hK
    have hKn : 0 < K := Nat.cast_pos.mp hKpos
    have hεK : ENNReal.ofReal C/(K:ℝ≥0∞) ≤ ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos hKpos]
      apply ENNReal.ofReal_le_ofReal
      exact (div_le_iff₀ hKpos).mpr (by
        have h' := (div_le_iff₀ hδ).mp ((le_max_right 0 (C/δ)).trans hK.le)
        simpa only [mul_comm] using h')
    have hBound := wp_bounded_moving_count_eventually T AC Cuts D M N FF hs03 hG Q n hc hclog K a η ha hη
    filter_upwards [hPos,hTail,hWaist,hSmall,hGeometry,hBound,eventually_ge_atTop (2:ℕ),
      ENNReal.tendsto_nhds_zero.1 hE _ (ENNReal.ofReal_pos.mpr hδ)]
      with g hPos hTail hWaist hSmall hGeometry hBound hg hE
    let TooMany : Set (G.Moduli g (n g) (fun _ => 0)) := {X | K ≤ Z g X}
    have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
    have hCover : Bad g ⊆ E g ∪ TooMany := by
      intro X hBad
      by_contra! hOut
      have hX : X ∉ E g := fun h => hOut (Or.inl h)
      have hKX : Z g X ≤ K := le_of_lt (lt_of_not_ge (fun h => hOut (Or.inr h)))
      obtain ⟨o,κ,hκ,leaf,hLeaf,hDef,hGeometry⟩ := hGeometry hs X hX
      have hActualWaist (i : Fin (Z g X)) : H.length (κ i) ≤ Real.log g := by
        apply le_trans _ hWaist
        have hMembership : H.length (κ i) ∈ {s : ℝ | 0 ≤ s ∧ a+η ≤ waistProfile s/(c g)^2} := by
          refine ⟨(H.length_pos (κ i)).le,(le_div_iff₀ (sq_pos_of_pos hPos)).mpr ?_⟩
          have h := hDef i
          rw [modelEnergy_eq_quarter_sub_waistProfile] at h
          linarith only [h]
        rw [moving_edge_model_superlevel_Icc (a+η) (c g) hA hPos hSmall] at hMembership
        exact hMembership.2
      have hDef' (i : Fin (Z g X)) : (a+η)*c g^2 ≤ 1/4-modelEnergy (H.length (κ i)) := by
        linarith only [hDef i]
      obtain ⟨z,hz,hImage,hCount⟩ := hBound hs X (Z g X) hKX o κ hκ leaf hLeaf hActualWaist hDef'
      exact hBad (hCount (hGeometry z hz hImage))
    have hTail' : wpProbability G g (n g) TooMany ≤ ENNReal.ofReal δ :=
      (hTail K hKn).trans hεK
    calc
      _ ≤ wpProbability G g (n g) (E g ∪ TooMany) := measure_mono hCover
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add hE hTail')
      _ = ε := by rw [← ENNReal.ofReal_add hδ.le hδ.le,show δ+δ=ε.toReal by dsimp [δ]; ring,
        ENNReal.ofReal_toReal hTop]
  have hOne : Tendsto (fun g => 1 - wpProbability G g (n g) (Bad g)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,tsub_zero] using (ENNReal.continuous_sub_left (a:=(1:ℝ≥0∞))
      (by simp)).tendsto 0 |>.comp hBad
  apply hOne.congr'
  filter_upwards [hPos,hSmall,eventually_ge_atTop (2:ℕ)] with g hPos hSmall hg
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let _ := wpProbability_isProbabilityMeasure G g (n g) hs (Q.uniformRegularity.1 g (n g) hs)
  have hMeas : MeasurableSet (Bad g) := by
    apply MeasurableSet.compl
    exact measurableSet_le ((measurable_of_countable (fun k:ℕ => (k:ℝ≥0∞))).comp
      (pantsEnergyCount_measurable H (b g) (sub_pos.mpr hSmall)
        (sub_lt_self _ (mul_pos hA (sq_pos_of_pos hPos))))) (sourcePositiveCount_measurable W hG Q g (n g) (t g))
  have hComp := measure_compl hMeas (measure_ne_top (wpProbability G g (n g)) _)
  rw [measure_univ] at hComp
  simpa only [Bad,Z,b,t,c,compl_ofPred,not_not] using hComp.symm

end WP.V5.Stage1.LiteralCutTransplant
