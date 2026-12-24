import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingCountProbability
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingGoodMomentLower
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap

/-! The original retained cutoff gives a uniform deterministic lower bound
for the actual gap defect on the same surface. -/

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
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.CriticalActualGap WP.V5.Spectral.SharpFirstMoment
open WP.V5.Spectral.FunnelEnergyProof
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hA : CompleteAmbient A} {B : SourceBundle A hA} {W : ClassicalWPSource B}

theorem positive_cusp_source_gap_eq_firstGap
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hn : 0<n)
    (X : G.Moduli g n (fun _ => 0)) :
    sourceActualGap W hG g n X = firstGap (sourceActualPoint W hG Q g n X) := by
  rw [sourceActualPoint_of_stable W hG Q g n hs,sourceActualGap,dite_eq_left hs]
  exact (firstGap_actual_measure (sourceLift W g n hs X).group (hG g n hs X)
    (Q.lowCounting g n hs X) (actual_source_cusp_not_compact W g n hs X hn)).symm

/-- On the actual cusped surface, a positive spectral prefix is equivalent to
the original uncapped gap lying below the same physical endpoint. -/
theorem positive_cusp_source_gap_le_iff_count_ne_zero
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (g n : ℕ) (hs : WP.Stable g n) (hn : 0<n)
    (X : G.Moduli g n (fun _ => 0)) (t : ℝ) (ht : t<1/4) :
    sourceActualGap W hG g n X≤t ↔ sourcePositiveCount W hG Q g n t X≠0 := by
  rw [positive_cusp_source_gap_eq_firstGap hG Q g n hs hn X,
    sourcePositiveCount_of_stable W hG Q g n hs t X,
    ← sourceActualPoint_of_stable W hG Q g n hs X]
  exact not_lt.symm.trans (not_congr (WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void
    (sourceActualPoint W hG Q g n X) t ht))

/-- The precise native (K.11) isolation condition on the retained physical
catalogue at b=c², with each marked two-cusp side and its actual neighborhood. -/
def OriginalRetainedPantsGeometry
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B)
    (n : ℕ → ℕ)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _ => 0)) → Finset (H.Primitive g (n g) X)) :
    Prop :=
  ∀ᶠ g in atTop, ∀ (hs : WP.Stable g (n g))
      (X : G.Moduli g (n g) (fun _ => 0)), ∀ γ∈C g X,
        (cuspScale g (n g))^2 ≤ 1/4-modelEnergy (H.length γ) ∧
          ∃ (o : T.Orbit g (n g) 1) (hγ : T.orbitMem o X (fun _ => γ))
            (j : Fin (T.cut o).components), PantsLeafData (T.cut o) 0 j ∧
            let B₀ := A.model g (n g) X
            let hc₀ := AC.complete_domain g (n g) X
            let l := sourceLift W g (n g) hs X
            let F := cutClasses B₀.surface hc₀ B₀.curves l
              (physicalCut A X (fun _ : Fin 1 => γ))
            ∀ z : ℍ, z∈cutOpen l.group F →
              sourceImage B₀ hc₀ l F z =
                ((Cuts.cut o X (fun _ => γ) hγ).piece j).point ''
                  intrinsicInterior ((Cuts.cut o X (fun _ => γ) hγ).piece j).model →
              Set.InjOn (ambientMap l.group F z)
                (coreNeighborhood l.group F z (edgeGoodRadius g (cuspScale g (n g))))

/-- The common physical K.17 cutoff transfers every actual retained waist
with deficit at least c² into the same surface's spectrum, with a uniform
loss o(c²). The explicit geometric input is the original isolation of each
physical retained cuff and its marked two-cusp side. -/
theorem wp_moving_actual_gap_ge_retained_of_original_trials
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource D M) (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (C : ∀ g, (X : G.Moduli g (n g) (fun _ => 0)) → Finset (H.Primitive g (n g) X))
    (hGood : OriginalRetainedPantsGeometry T AC Cuts W n C) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0),
      retainedPantsPhysicalDeficit H (C g X) ≤
        (1/4-sourceActualGap W hG g (n g) X)+ε*(cuspScale g (n g))^2 := by
  unfold OriginalRetainedPantsGeometry at hGood
  intro ε hε
  let η := min ε (1/2:ℝ)
  have hη : 0<η := lt_min hε (by norm_num)
  have hηLE : η≤ε := min_le_left _ _
  have hηCap : η≤1/2 := min_le_right _ _
  obtain ⟨hPos,hLog⟩ := original_moving_log_waist_regime n hc hclog
  have hWaist := moving_waist_cutoff_le_log_eventually n hc hPos hLog 1 one_pos
  have hSmall : ∀ᶠ g : ℕ in atTop, (cuspScale g (n g))^2 < 1/4 := by
    have h := hc.pow 2
    rw [zero_pow (by decide : (2:ℕ)≠0)] at h
    exact h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))
  have hTrials := wp_bounded_moving_count_uniform T AC Cuts D M N FF hs03 hG Q n hc hclog
    1 (1/2) η (by norm_num) hη
  filter_upwards [hTrials,hGood,hPos,hWaist,hSmall,eventually_ge_atTop (2:ℕ)]
    with g hT hGood hC hW hSmall hg
  intro X
  let c := cuspScale g (n g)
  have hc₂ : 0<c^2 := sq_pos_of_pos hC
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hn : 0<n g := by
    by_contra! h
    have hz : n g=0 := by omega
    simp only [cuspScale,hz,Nat.cast_zero,zero_div,lt_irrefl] at hC
  have hSpectral := positive_cusp_source_gap_eq_firstGap hG Q g (n g) hs hn X
  have hGap := firstGap_bounds (sourceActualPoint W hG Q g (n g) X)
  rw [← hSpectral] at hGap
  let bound := (1/4-sourceActualGap W hG g (n g) X)+ε*c^2
  have hBound : 0≤bound := add_nonneg (sub_nonneg.mpr hGap.2) (mul_nonneg hε.le hc₂.le)
  change (((C g X).sup (fun γ => Real.toNNReal (1/4-modelEnergy (H.length γ))) : ℝ≥0) : ℝ)≤bound
  rw [← Real.coe_toNNReal _ hBound]
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro γ hγ
  apply Real.toNNReal_le_iff_le_coe.mpr
  rw [Real.coe_toNNReal _ hBound]
  obtain ⟨hDef,o,ho,j,hLeaf,hNeighborhood⟩ := hGood hs X γ hγ
  let β := modelEnergy (H.length γ)
  let a := (1/4-β)/c^2-η
  have hhalf : 1/2≤a := by
    have h : (1:ℝ)≤(1/4-β)/c^2 :=
      (le_div_iff₀ hc₂).mpr (by simpa only [one_mul] using hDef)
    dsimp only [a] at ⊢
    linarith only [h,hηCap]
  have hMul : (a+η)*c^2=1/4-β := by
    dsimp only [a]
    rw [sub_add_cancel,div_mul_cancel₀ _ hc₂.ne']
  have hTval : 1/4-a*c^2=β+η*c^2 := by linarith only [show (a+η)*c^2=a*c^2+η*c^2 by ring,hMul]
  have hβ : 0<β := (actual_model_energy_range ⟨H.length γ,H.length_pos γ⟩).1
  have ht : 0<1/4-a*c^2 := by rw [hTval]; positivity
  have ht' : 1/4-a*c^2<1/4 := sub_lt_self _ (mul_pos (lt_of_lt_of_le (by norm_num) hhalf) hc₂)
  have hWγ : H.length γ≤Real.log g := by
    apply le_trans _ hW
    have hMembership : H.length γ ∈ {s : ℝ | 0 ≤ s ∧ 1 ≤ waistProfile s/c^2} := by
      refine ⟨(H.length_pos γ).le,(le_div_iff₀ hc₂).mpr ?_⟩
      rw [modelEnergy_eq_quarter_sub_waistProfile] at hDef
      simpa only [one_mul] using (show c^2≤waistProfile (H.length γ) by linarith only [hDef])
    have hSmall' : (1:ℝ)*c^2<1/4 := by simpa only [one_mul] using hSmall
    rw [moving_edge_model_superlevel_Icc 1 c one_pos hC hSmall'] at hMembership
    exact hMembership.2
  obtain ⟨z,hz,hImage,hCount⟩ := hT a hhalf ht hs X 1 le_rfl o (fun _ => γ) ho
    (fun _ => j) (fun i => Subsingleton.elim i 0 ▸ hLeaf) (fun _ => hWγ) (fun _ => hMul.le)
  have hInj := (joint_projection_injective_iff _ _ _ _).mpr
    ⟨fun i => hNeighborhood (z i) (hz i) (hImage i),
      fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩
  have hPrefix := hCount hInj
  have hNZ : sourcePositiveCount W hG Q g (n g) (1/4-a*c^2) X≠0 := by
    intro he
    rw [he,Nat.cast_one] at hPrefix
    exact (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞)<1)) hPrefix
  have hFirstGap := (positive_cusp_source_gap_le_iff_count_ne_zero hG Q g (n g) hs hn X _ ht').2 hNZ
  rw [hTval] at hFirstGap
  have hεη := mul_le_mul_of_nonneg_right hηLE hc₂.le
  change 1/4-β≤bound
  dsimp only [bound]
  linarith only [hFirstGap,hεη]

#print axioms wp_moving_actual_gap_ge_retained_of_original_trials
end WP.V5.Stage1.LiteralCutTransplant
