import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount
import Papers.WP.Proof.Spectral.CriticalMatching.ActualPointProcessMatching.SourceGap
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.CriticalMatching.SharpCountMatching.CountEvents
import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Budget
import Papers.WP.Proof.Spectral.FixedEnergy.IsolatedPantsLowerCount

/-! The one-vector implication used for the fixed physical rare gap.
The geometric cutoff is selected before genus tends to infinity. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory Real WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.CriticalActualGap WP.V5.Spectral.SharpFirstMoment
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

private theorem fixed_trial_scalar_cutoff (d : ℝ) (hd : 0 < d) :
    Tendsto (fun G₀ : ℕ => exp (-d*(2+sqrt (log G₀)))) atTop (𝓝 0) := by
  apply tendsto_exp_atBot.comp
  have hlog : Tendsto (fun G₀ : ℕ => log (G₀:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := tendsto_sqrt_atTop.comp hlog
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [hs.eventually (eventually_ge_atTop (-(b/d)))] with G₀ hG₀
  have hm := mul_le_mul_of_nonneg_left hG₀ hd.le
  rw [mul_neg,mul_div_cancel₀ b hd.ne'] at hm
  dsimp only [Function.comp_apply] at hm ⊢
  linarith

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- At any pair of fixed physical deficits, one actual cut eligible at
one fixed radius implies the true lower-energy gap on the same surface.
There is no lower bound on the waist length and no logarithmic cusp regime. -/
theorem wp_fixed_rare_gap_of_original_pants
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (t b : ℝ) (ht : 0 < t) (htb : t < b) (hb : b < 1/4) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ g in atTop,
      ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _=>0))
        (γ : H.Primitive g (n g) X) (o : T.Orbit g (n g) 1)
        (hγ : T.orbitMem o X (fun _ : Fin 1 => γ)) (j : Fin (T.cut o).components)
        (_hj : PantsLeafData (T.cut o) 0 j)
        (_hDef : b ≤ 1/4-modelEnergy (H.length γ)),
      let B₀ := A.model g (n g) X
      let h₀ := AC.complete_domain g (n g) X
      let l := sourceLift W g (n g) hs X
      let F := cutClasses B₀.surface h₀ B₀.curves l (physicalCut A X (fun _ : Fin 1 => γ))
      (∀ z : ℍ, z ∈ cutOpen l.group F →
        sourceImage B₀ h₀ l F z =
          ((Cuts.cut o X (fun _ => γ) hγ).piece j).point ''
            intrinsicInterior ((Cuts.cut o X (fun _ => γ) hγ).piece j).model →
        InjOn (ambientMap l.group F z) (coreNeighborhood l.group F z R)) →
      t ≤ 1/4-sourceActualGap W hG g (n g) X := by
  let η := b-t
  have hη : 0 < η := sub_pos.mpr htb
  have htq : t < 1/4 := htb.trans hb
  have htb₀ := ht.trans htb
  have hA : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hκ : 0 < (4*sqrt 40*uniformFunnelCutoffConstant) :=
    mul_pos (by positivity) uniformFunnelCutoffConstant_pos
  have hMass₀ := fixed_trial_scalar_cutoff (2*sqrt b) (by positivity)
  have hRes₀ := (fixed_trial_scalar_cutoff (sqrt b) (sqrt_pos.mpr htb₀)).const_mul
    (4*sqrt 40*uniformFunnelCutoffConstant)
  rw [mul_zero] at hRes₀
  obtain ⟨G₀,hM,hE⟩ := (show ∀ᶠ G₀ : ℕ in atTop,
      exp (-(2*sqrt b)*(2+sqrt (log G₀))) ≤ 3/4 ∧
      (4*sqrt 40*uniformFunnelCutoffConstant)*exp (-sqrt b*(2+sqrt (log G₀))) ≤ η/4 from by
    filter_upwards [hMass₀.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 3/4)),
      hRes₀.eventually (gt_mem_nhds (show 0 < η/4 by positivity))] with k hk hm
    exact ⟨hk.le,hm.le⟩).exists
  let R₀ := edgeGoodRadius G₀ 1
  have hR₀ : 0 < R₀ := by
    unfold R₀ edgeGoodRadius edgeRadius edgeTransition
    positivity
  refine ⟨R₀,hR₀,?_⟩
  obtain ⟨S,hS,_,hSDef⟩ := modelEnergy_prefix_cutoff (1/4-b) (sub_pos.mpr hb) (sub_lt_self _ htb₀)
  let f := sinh (edgeRadius G₀ 1 + edgeTransition 1)
  have hf : 0 ≤ f := sinh_nonneg_iff.mpr (by unfold edgeRadius edgeTransition; positivity)
  let V := 2*Real.pi+S*f
  have hV : 0 ≤ V := add_nonneg hA.le (mul_nonneg hS.le hf)
  let A₀ (g : ℕ) := 2*Real.pi*(g:ℝ)
  have htInf : Tendsto A₀ atTop atTop := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hA
  have hRat : Tendsto (fun g => sqrt (V/A₀ g)) atTop (𝓝 0) := by
    have h := (continuous_sqrt.continuousAt (x:=(0:ℝ))).tendsto.comp (htInf.const_div_atTop V)
    change Tendsto (fun g => sqrt (V/A₀ g)) atTop (𝓝 (sqrt 0)) at h
    rwa [sqrt_zero] at h
  have hShift := hRat.const_mul (2*(1/4-t))
  rw [mul_zero] at hShift
  filter_upwards [hRat.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hShift.eventually (gt_mem_nhds (show 0 < η/2 by positivity)),eventually_ge_atTop (2:ℕ),
    hn.eventually_ge_atTop 1] with g hRat hShift hg hng
  intro hs X γ o hγ j hj hDef
  dsimp only
  intro hInj
  let B₀ := A.model g (n g) X
  let h₀ := AC.complete_domain g (n g) X
  let l := sourceLift W g (n g) hs X
  let F := cutClasses B₀.surface h₀ B₀.curves l (physicalCut A X (fun _ : Fin 1 => γ))
  let s (_ : Fin 1) : Waist := ⟨H.length γ,H.length_pos γ⟩
  have hLen : H.length γ ≤ S :=
    (hSDef _ (H.length_pos γ).le).mp (by linarith only [hDef])
  have hVb : movingFunnelSupportArea s G₀ 1 ≤ V := by
    unfold movingFunnelSupportArea
    rw [Fin.sum_univ_one]
    change 2*Real.pi+H.length γ*f ≤ 2*Real.pi+S*f
    exact add_le_add_right (mul_le_mul_of_nonneg_right hLen hf) _
  have hApos : 0 < A₀ g := mul_pos hA (Nat.cast_pos.mpr (by omega))
  have hArea : A₀ g ≤ (ActualPDE.surfaceArea l.group).real univ := by
    change A₀ g ≤ (OrbitSurface.area l.group univ).toReal
    have hg₂ : 2 ≤ (g:ℝ) := by exact_mod_cast hg
    have hng' : 0 ≤ (n g:ℝ) := Nat.cast_nonneg _
    rw [ActualLowMean.original_source_area T A AC B W g (n g) hs X,ENNReal.toReal_ofReal
      (mul_nonneg hA.le (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hA.le
  have hRatio : sqrt (movingFunnelSupportArea s G₀ 1 / (ActualPDE.surfaceArea l.group).real univ) ≤
      sqrt (V/A₀ g) := sqrt_le_sqrt
    ((div_le_div_of_nonneg_right hVb (hApos.trans_le hArea).le).trans
      (div_le_div_of_nonneg_left hV hApos hArea))
  have hηb : t+η = b := by dsimp only [η]; ring
  have hnc := actual_source_cusp_not_compact W g (n g) hs X (by omega)
  have hM' : exp (-2*sqrt (t+η)*(2+sqrt ((1:ℝ)*log G₀))) ≤ 3/4 := by
    simpa only [hηb,one_mul,neg_mul] using hM
  have hE' : (4*sqrt 40*uniformFunnelCutoffConstant) *
      exp (-sqrt (t+η)*(2+sqrt ((1:ℝ)*log G₀))) ≤ η/4 := by
    simpa only [hηb,one_mul] using hE
  have hBound : 2*(1/4-t*(1:ℝ)^2) *
      sqrt (movingFunnelSupportArea s G₀ 1 / (ActualPDE.surfaceArea l.group).real univ) ≤ η/2*(1:ℝ)^2 := by
    simp only [one_pow,mul_one]
    exact (mul_le_mul_of_nonneg_left hRatio (by positivity [sub_pos.mpr htq])).trans hShift.le
  obtain ⟨z,hz,hImage,hCount⟩ :=
    source_original_pants_leaf_count_at_cutoff_index D M N FF hs03 T AC Cuts g (n g) 1 o X (fun _ => γ) hγ
      (B.regularity g (n g) hs X) l G₀ (fun _ => j) (fun i => Subsingleton.elim i 0 ▸ hj)
      (hG g (n g) hs X) hnc 1 t η one_pos ht hη (by simpa only [one_pow,mul_one] using sub_pos.mpr htq)
      (fun _ => by simpa only [hηb,one_pow,mul_one] using hDef) hM' hE' (hRatio.trans_lt hRat) hBound
  have hJoint := (joint_projection_injective_iff l.group (fun _ => F) z (fun _ => R₀)).mpr
    ⟨fun i => hInj (z i) (hz i) (hImage i), fun i j h => False.elim (h (Subsingleton.elim i j))⟩
  have hSpec := hCount hJoint
  simp only [Nat.cast_one,one_pow,mul_one] at hSpec
  rw [point_spectral_prefix_eq _ _ _ (sub_lt_self (1/4) ht)] at hSpec
  have hZero : (sourceActualPoint W hG Q g (n g) X).toMeasure {e | e.val ≤ 1/4-t} ≠ 0 := by
    rw [sourceActualPoint_of_stable W hG Q g (n g) hs]
    change ActualOperator.lowEnergyMeasure l.group (hG g (n g) hs X) {e | e.val ≤ 1/4-t} ≠ 0
    exact fun hz => (not_le_of_gt (zero_lt_one : (0:ℝ≥0∞) < 1)) (by rwa [hz] at hSpec)
  have hGap : firstGap (sourceActualPoint W hG Q g (n g) X) = sourceActualGap W hG g (n g) X := by
    rw [sourceActualPoint_of_stable W hG Q g (n g) hs,sourceActualGap,dite_eq_left hs]
    exact firstGap_actual_measure l.group (hG g (n g) hs X) (Q.lowCounting g (n g) hs X) hnc
  have he := WP.V5.Stage1.ModelGap.firstGap_gt_iff_prefix_void (sourceActualPoint W hG Q g (n g) X)
    _ (sub_lt_self (1/4) ht)
  rw [hGap] at he
  linarith only [le_of_not_gt (fun hp => hZero (he.mp hp))]

end WP.V5.Stage1.FixedEnergy
