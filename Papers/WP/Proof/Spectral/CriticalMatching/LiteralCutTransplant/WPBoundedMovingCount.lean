import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingTrialScales
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.CriticalMatching.LocalizedLowerCount.SpectralCount
import Papers.WP.Proof.Spectral.ActualLowEnergyTailMean.Budget
import Papers.WP.Proof.Spectral.FixedEnergy.IsolatedPantsLowerCount

/-! A uniform original-WP consequence of (K.17)–(K.18): after a bounded
count and waist cap, only the original moving good geometry is needed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.IntrinsicULift WP.V5.Stage1.LeafNeighborhood
open WP.V5.PreassignedCut WP.V5.Stage1.PrimitiveTransport WP.V5.Stage1.CutNeighborhood
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.IntrinsicBoundary
open WP.V5.Spectral WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.FixedEnergy
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}

/-- The original physical trial estimate holds simultaneously above a fixed scaled
deficit threshold. Its errors are uniform on the entire bounded-cut family. -/
theorem wp_bounded_moving_count_uniform
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (K : ℕ) (a₀ η : ℝ) (ha₀ : 0 < a₀) (hη : 0 < η) :
    ∀ᶠ g in atTop,
    let c := cuspScale g (n g)
    ∀ (a : ℝ) (_ha : a₀≤a) (_ht : 0<1/4-a*c^2) (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)) (k : ℕ) (_hk : k ≤ K)
      (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X) (hκ : T.orbitMem o X κ)
      (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (_hWaist : ∀ i, H.length (κ i) ≤ Real.log g)
      (_hDef : ∀ i, (a+η)*c^2 ≤ 1/4 - modelEnergy (H.length (κ i))),
    let B₀ := A.model g (n g) X
    let hc₀ := AC.complete_domain g (n g) X
    let l := sourceLift W g (n g) hs X
    let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B₀ hc₀ l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)) →
      (k:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4-a*c^2) X) := by
  let cap (g : ℕ) (_ : Fin K) : Waist := ⟨max 1 (Real.log g),zero_lt_one.trans_le (le_max_left _ _)⟩
  have hL : ∀ᶠ g : ℕ in atTop, 1 ≤ Real.log (g : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have hCap : ∀ᶠ g in atTop, ∀ i, (cap g i).val ≤ 1*Real.log g := by
    filter_upwards [hL] with g hg i
    exact (max_eq_right hg).le.trans_eq (one_mul _).symm
  let area (g : ℕ) : ℝ := 2 * Real.pi * g
  have hAreaPos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hScale := moving_funnel_count_scales_of_log_waists_eventually n (fun _ => K) cap area K 1 (2 * Real.pi) zero_le_one hAreaPos
    (Eventually.of_forall fun _ => le_rfl) hCap
    (Eventually.of_forall fun _ => le_rfl) hc hlog a₀ η ha₀ hη
  filter_upwards [hScale,hL,eventually_ge_atTop (2 : ℕ)] with g hg hL hg₂
  dsimp only at hg ⊢
  obtain ⟨hc',_,hMassBase,hResidualBase,hSmall,hShift⟩ := hg
  intro a has ht hs X k hk o κ hκ leaf hleaf hWaist hDef
  let c := cuspScale g (n g)
  let l := sourceLift W g (n g) hs X
  let s (i : Fin k) : Waist := ⟨H.length (κ i),H.length_pos (κ i)⟩
  have hn : 0 < n g := by
    by_contra! h
    have hz : n g = 0 := Nat.eq_zero_of_le_zero h
    simp [cuspScale,hz] at hc'
  have hnc := ActualSourceNoncompact.actual_source_cusp_not_compact W g (n g) hs X hn
  have hArea : area g ≤ (ActualPDE.surfaceArea l.group).real univ := by
    change area g ≤ (OrbitSurface.area l.group univ).toReal
    have hg₂' : 2 ≤ (g : ℝ) := by exact_mod_cast hg₂
    have hn' : 0 ≤ (n g : ℝ) := Nat.cast_nonneg _
    rw [ActualLowMean.original_source_area T A AC B W g (n g) hs X, ENNReal.toReal_ofReal
      (mul_nonneg hAreaPos.le (by linarith))]
    exact mul_le_mul_of_nonneg_left (by linarith) hAreaPos.le
  have hAreaBase : 0 < area g := mul_pos hAreaPos (Nat.cast_pos.mpr (by omega))
  have hRadius : 0 ≤ edgeRadius g c + edgeTransition c := by
    exact add_nonneg (div_nonneg (by linarith [Real.sqrt_nonneg (c*Real.log g)]) hc'.le) (inv_nonneg.mpr hc'.le)
  have hSinh := Real.sinh_nonneg_iff.mpr hRadius
  have hCapLen (i : Fin K) : (cap g i).val = Real.log g := max_eq_right hL
  have hSums : movingFunnelSupportArea s g c ≤ movingFunnelSupportArea (cap g) g c := by
    let b := Real.sinh (edgeRadius g c+edgeTransition c)
    let U := 2*Real.pi+Real.log g*b
    have hU : 0 ≤ U := add_nonneg hAreaPos.le (mul_nonneg (zero_le_one.trans hL) hSinh)
    calc
      _ ≤ ∑ _ : Fin k, U := by
        unfold movingFunnelSupportArea
        exact Finset.sum_le_sum fun i _ => add_le_add_right (mul_le_mul_of_nonneg_right (hWaist i) hSinh) _
      _ = (k:ℝ)*U := by simp
      _ ≤ (K:ℝ)*U := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hU
      _ = _ := by simp [movingFunnelSupportArea,hCapLen,U,b,mul_add]
  have hSupNonneg : 0 ≤ movingFunnelSupportArea (cap g) g c := by
    exact Finset.sum_nonneg fun i _ => add_nonneg hAreaPos.le (mul_nonneg ((zero_le_one.trans hL).trans_eq (hCapLen i).symm) hSinh)
  have hRatio : Real.sqrt (movingFunnelSupportArea s g c / (ActualPDE.surfaceArea l.group).real univ) ≤
      Real.sqrt (movingFunnelSupportArea (cap g) g c / area g) := by
    apply Real.sqrt_le_sqrt
    exact (div_le_div_of_nonneg_right hSums (hAreaBase.trans_le hArea).le).trans
      (div_le_div_of_nonneg_left hSupNonneg hAreaBase hArea)
  have ha : 0<a := ha₀.trans_le has
  have hSqrt : Real.sqrt (a₀+η)≤Real.sqrt (a+η) := Real.sqrt_le_sqrt (by linarith only [has])
  have hT : 0≤2+Real.sqrt (c*Real.log g) := by positivity
  have hProd := mul_le_mul_of_nonneg_right hSqrt hT
  have hMass : Real.exp (-2*Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g)))≤3/4 :=
    (Real.exp_le_exp.mpr (by linarith only [hProd])).trans hMassBase
  have hC : 0≤4*Real.sqrt 40*uniformFunnelCutoffConstant := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      uniformFunnelCutoffConstant_pos.le
  have hResidual : (4*Real.sqrt 40*uniformFunnelCutoffConstant) *
      Real.exp (-Real.sqrt (a+η)*(2+Real.sqrt (c*Real.log g)))≤η/4 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hProd])) hC).trans hResidualBase
  have hTle : 2*(1/4-a*c^2)≤2*(1/4-a₀*c^2) := by
    have h := mul_le_mul_of_nonneg_right has (sq_nonneg c)
    linarith only [h]
  have hShift' := ((mul_le_mul_of_nonneg_left hRatio (mul_nonneg (by norm_num : 0≤(2:ℝ)) ht.le)).trans
    (mul_le_mul_of_nonneg_right hTle (Real.sqrt_nonneg _))).trans hShift
  have hBase := source_original_pants_leaf_moving_count D M N FF hs03 T AC Cuts g (n g) k o X κ hκ
    (B.regularity g (n g) hs X) l leaf hleaf (hG g (n g) hs X) hnc c a η hc' ha hη ht hDef
    hMass hResidual (hRatio.trans_lt hSmall) hShift'
  obtain ⟨z,hz,hY,hCount⟩ := hBase
  refine ⟨z,hz,hY,?_⟩
  intro hInj
  rw [sourcePositiveCount_of_stable W hG Q g (n g) hs]
  have hCount' := hCount hInj
  rw [point_spectral_prefix_eq _ _ _ (by linarith [mul_pos ha (sq_pos_of_pos hc')])] at hCount'
  exact hCount'


/-- Uniform no-loss positive multiplicity on the identical WP spectral
source in the exact (16.3) regime. The indexed given original cut is the sole
geometric antecedent after its model deficits, count and waists are bounded. -/
theorem wp_bounded_moving_count_eventually
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (K : ℕ) (a η : ℝ) (ha : 0 < a) (hη : 0 < η) :
    ∀ᶠ g in atTop,
    let c := cuspScale g (n g)
    ∀ (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0)) (k : ℕ) (_hk : k ≤ K)
      (o : T.Orbit g (n g) k) (κ : Fin k → H.Primitive g (n g) X) (hκ : T.orbitMem o X κ)
      (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (_hWaist : ∀ i, H.length (κ i) ≤ Real.log g)
      (_hDef : ∀ i, (a+η)*c^2 ≤ 1/4 - modelEnergy (H.length (κ i))),
    let B₀ := A.model g (n g) X
    let hc₀ := AC.complete_domain g (n g) X
    let l := sourceLift W g (n g) hs X
    let F := cutClasses B₀.surface hc₀ B₀.curves l (physicalCut A X κ)
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen l.group F),
      (∀ i, sourceImage B₀ hc₀ l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z (fun _ => edgeGoodRadius g c)) →
      (k:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g (n g) (1/4-a*c^2) X) := by
  have hb : Tendsto (fun g => a*(cuspScale g (n g))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ)≠0),mul_zero] using (hc.pow 2).const_mul a
  filter_upwards [wp_bounded_moving_count_uniform T AC Cuts D M N FF hs03 hG Q n hc hlog K a η ha hη,
    hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with g hg hgt
  dsimp only at hg ⊢
  exact hg a le_rfl (sub_pos.mpr hgt)

end WP.V5.Stage1.LiteralCutTransplant
