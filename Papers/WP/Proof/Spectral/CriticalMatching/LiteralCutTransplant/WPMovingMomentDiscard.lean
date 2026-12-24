import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMomentCatalogue
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedMeasurable
import Papers.WP.Proof.Spectral.Scalar.EdgeRadiusNumerical

/-! The relative marked discard estimate for the actual gap moments. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Geometry.HyperbolicModel
open PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral.ActualMovingTests
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.HeckeTailMomentProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open scoped ENNReal _root_.Topology

private theorem physical_waist_sq_le_profile (t : ℝ) (ht : 0 < t) (htq : t < 1 / 4) :
    (edgeWaistCutoff t 1)^2 ≤ 4*edgeProfileTailLength t := by
  let s := edgeWaistCutoff t 1
  obtain ⟨hs,hJ⟩ := moving_edge_physical_sinh_prefix_eq t ht htq
  change 0<s at hs
  change (∫ u in Icc (0:ℝ) s, 2*Real.sinh (u/2)) = 2*edgeProfileTailLength t at hJ
  rw [integral_const_mul,moving_edge_sinh_prefix_integral s hs.le] at hJ
  have hC : Real.cosh (s/2) = 1+2*(Real.sinh (s/4))^2 := by
    rw [show s/2=2*(s/4) by ring,Real.cosh_two_mul]
    linarith only [Real.cosh_sq_sub_sinh_sq (s/4)]
  have hS := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 4 by positivity)
  have hS' := pow_le_pow_left₀ (show 0 ≤ s / 4 by positivity) hS 2
  rw [hC] at hJ
  change s^2 ≤ 4*edgeProfileTailLength t
  linarith

set_option maxHeartbeats 800000 in
-- The power comparison combines three real asymptotics and their eventual expansions.
private theorem moment_growing_cut_witness_rate_sharp (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ g : ℕ in atTop,
      let c := cuspScale g (n g)
      let L := 4*(edgeWaistCutoff 1 c+(2*edgeGoodRadius g c+1))
      Real.exp (9*(L+1))*(g:ℝ)^((-1:ℝ)/2) ≤ c^2*(g:ℝ)^((-1:ℝ)/2 + ε) := by
  intro ε hε
  let c (g : ℕ) := cuspScale g (n g)
  let S (g : ℕ) := edgeWaistCutoff 1 (c g)
  let R (g : ℕ) := edgeGoodRadius g (c g)
  let L (g : ℕ) := 4*(S g+(2*R g+1))
  let logg (g : ℕ) := Real.log (g:ℝ)
  obtain ⟨hcPos,hlog⟩ := original_moving_log_waist_regime n hc hclog
  have hc' : Tendsto c atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c hc hcPos
  have hlogs : Tendsto logg atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hS : Tendsto (fun g => S g/logg g) atTop (𝓝 0) :=
    (moving_edge_waist_cutoff_sublog c hc' hlog 1 one_pos).tendsto_div_nhds_zero
  have hR : Tendsto (fun g => R g/logg g) atTop (𝓝 0) :=
    (WP.V5.Stage1.CriticalMovingNumerics.edge_radius_numerical_proved n hc hclog).1
  have hInv : Tendsto (fun g => 1/logg g) atTop (𝓝 0) := by
    simpa only [one_div,one_mul,mul_zero,Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp hlogs).const_mul (1:ℝ)
  have hBudget : Tendsto (fun g => 9*(L g+1)/logg g) atTop (𝓝 0) := by
    simpa only [L,mul_div_assoc,add_div,mul_zero,add_zero] using
      ((((hS.add ((hR.const_mul 2).add hInv)).const_mul 4).add hInv).const_mul 9)
  have hε₂ : 0 < ε/2 := div_pos hε (by norm_num)
  have hε₄ : 0 < ε/4 := div_pos hε (by norm_num)
  have hPoly : ∀ᶠ g : ℕ in atTop, ‖logg g‖ ≤ 1*‖(g:ℝ)^(ε/4)‖ :=
    ((isLittleO_log_rpow_atTop hε₄).comp_tendsto
      tendsto_natCast_atTop_atTop).def one_pos
  filter_upwards [hBudget.eventually (gt_mem_nhds hε₂), hPoly,
    hlogs.eventually (eventually_gt_atTop (0:ℝ)),
    hclog.eventually (eventually_ge_atTop (1:ℝ)), hcPos,
    eventually_ge_atTop (2:ℕ)] with g hBudget hPoly hLog hCg hcPos hg
  change 0 < logg g at hLog
  have hg₀ : 0 < (g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hPow : 0 < (g:ℝ)^(ε/4) := Real.rpow_pos_of_pos hg₀ _
  have hLogPow : logg g ≤ (g:ℝ)^(ε/4) := by
    simpa only [Real.norm_eq_abs, abs_of_pos hLog, abs_of_pos hPow, one_mul] using hPoly
  have hCpow : 1 ≤ c g*(g:ℝ)^(ε/4) :=
    hCg.trans (mul_le_mul_of_nonneg_left hLogPow hcPos.le)
  have hInvle : (g:ℝ)^(-(ε/4)) ≤ c g := by
    rw [Real.rpow_neg hg₀.le, ← one_div]
    exact (div_le_iff₀ hPow).mpr hCpow
  have hCsq : (g:ℝ)^(-(ε/2)) ≤ (c g)^2 := by
    have hsquare := pow_le_pow_left₀ (Real.rpow_nonneg hg₀.le _) hInvle 2
    rwa [← Real.rpow_mul_natCast hg₀.le,
      show -(ε/4)*(2:ℕ) = -(ε/2) by (norm_num; ring)] at hsquare
  have hE : Real.exp (9*(L g+1)) ≤ (g:ℝ)^(ε/2) := by
    rw [Real.rpow_def_of_pos hg₀, mul_comm (Real.log (g:ℝ))]
    exact Real.exp_le_exp.mpr ((div_lt_iff₀ hLog).mp hBudget).le
  change Real.exp (9*(L g+1))*(g:ℝ)^((-1:ℝ)/2) ≤ (c g)^2*(g:ℝ)^((-1:ℝ)/2+ε)
  calc
    _ ≤ (g:ℝ)^(ε/2)*(g:ℝ)^((-1:ℝ)/2) :=
      mul_le_mul_of_nonneg_right hE (Real.rpow_nonneg hg₀.le _)
    _ = (g:ℝ)^(-(ε/2))*(g:ℝ)^((-1:ℝ)/2+ε) := by
      rw [← Real.rpow_add hg₀, ← Real.rpow_add hg₀]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hCsq (Real.rpow_nonneg hg₀.le _)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B) (n : ℕ → ℕ)

set_option maxHeartbeats 1600000 in
-- The integral comparison unfolds the dependent multicurve and WP measure data.
include RG MI in
/-- A square of the physical mark is retained in the bad-cut mean. This gives
the relative discard simultaneously across the entire K.5 moment window. -/
private theorem original_moment_catalogue_relative_discard_of_rate_budget
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (ρ : ℝ)
    (hBudgetRate : ∀ᶠ g : ℕ in atTop,
      let c := cuspScale g (n g)
      let L := 4 * (edgeWaistCutoff 1 c + (2 * edgeGoodRadius g c + 1))
      Real.exp (9 * (L + 1)) * (g : ℝ) ^ ((-1 : ℝ) / 2) ≤ c ^ 2 * (g : ℝ) ^ (-ρ)) :
    ∃ C : ℝ, 0<C ∧
      OriginalRetainedWindowDiscard n (originalMomentCatalogue AC Cuts W n)
        (fun g => C/(g:ℝ)^ρ) := by
  let c (g : ℕ) := cuspScale g (n g)
  obtain ⟨hp,hlog⟩ := original_moving_log_waist_regime n hc hclog
  have hN := weak_moving_cusps_tendsto n hp hlog
  have hNbound : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g:ℝ) ≤ 1*Real.sqrt g := by
    filter_upwards [hN.eventually_ge_atTop (2:ℕ),hc.eventually (gt_mem_nhds zero_lt_one),
      eventually_ge_atTop (2:ℕ)] with g hn hc₁ hg
    have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
    change (n g:ℝ)/Real.sqrt g < 1 at hc₁
    exact ⟨by omega,((div_lt_iff₀ (Real.sqrt_pos_of_pos hg₀)).mp hc₁).le⟩
  obtain ⟨C,hC,hMarked⟩ := moving_marked_one_waist_expectation_rate T MI n 1 one_pos hNbound
  obtain ⟨D,_,hD,_,hFull⟩ := moving_edge_full_physical_first_pair_bounds T MI n hc hp hlog
    (1/4) (by norm_num) (by norm_num)
  let κ := edgeIntensityConstant
  have hκ : 0<κ := by unfold κ edgeIntensityConstant; positivity
  refine ⟨16*C/κ,by positivity,?_⟩
  have hDecay : Tendsto (fun g : ℕ => D*(g:ℝ)^(-((1:ℝ)/4))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).const_mul D
  have hCat := original_moment_catalogue_windows AC Cuts W n hc hclog
  unfold OriginalRetainedWindowCatalogue at hCat
  unfold OriginalRetainedWindowDiscard
  filter_upwards [hMarked,hFull,hCat,hBudgetRate,hp,
    hN.eventually_ge_atTop (2:ℕ),eventually_ge_atTop (2:ℕ),
    hDecay.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
      with g hMarked hFull hCat hBudget hc₀ hn hg hDecay
  intro t ht
  let Ω := G.Moduli g (n g) (fun _ => 0)
  let μ := wpProbability G g (n g)
  let F (X : Ω) := pantsEnergyCount H X (1/4-t)
  let Z (X : Ω) := retainedPantsPhysicalCount H (originalMomentCatalogue AC Cuts W n g X) t
  let Δ (X : Ω) := F X-Z X
  let S := edgeWaistCutoff 1 (c g)
  let s := edgeWaistCutoff t 1
  let r := edgeGoodRadius g (c g)
  let L := 4*(S+(2*r+1))
  let β := (n g:ℝ)*(n g-1)/g
  let Ht := edgeProfileTailLength t
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have ht₀ : 0<t := (sq_pos_of_pos hc₀).trans_le ht.1
  have hg₀ : 0<(g:ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₂ : (2:ℝ)≤n g := by exact_mod_cast hn
  have hch : 0≤Ht := (actual_edge_tail_exact t ht₀ ht.2).1.le
  have hSource : (c g)^2 = (n g:ℝ)^2/g := by
    simp only [c,cuspScale,div_pow,Real.sq_sqrt hg₀.le]
  have hHalf : (c g)^2/2≤β := by
    rw [hSource,div_div, mul_comm (g:ℝ) 2,←div_div]
    apply div_le_div_of_nonneg_right _ hg₀.le
    have h := mul_nonneg (show 0≤(n g:ℝ) by positivity) (show 0≤(n g:ℝ)-2 by linarith)
    nlinarith only [h]
  obtain ⟨hF,hFirst,_,_⟩ := hFull t ht
  change Integrable (fun X => (F X:ℝ)) μ at hF
  change |(∫ X,(F X:ℝ) ∂μ)-β*κ*Ht| ≤ D*(g:ℝ)^(-(1/4:ℝ))*(β*κ*Ht) at hFirst
  have hMean : (c g)^2*κ*Ht/4 ≤ ∫ X,(F X:ℝ) ∂μ := by
    have hβ₀ : 0 ≤ β := (by positivity : 0 ≤ (c g) ^ 2 / 2).trans hHalf
    have hB₀ : 0 ≤ β * κ * Ht := mul_nonneg (mul_nonneg hβ₀ hκ.le) hch
    have hD' := mul_le_mul_of_nonneg_right hDecay.le hB₀
    have hF' := (abs_le.mp hFirst).1
    have hβ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHalf hκ.le) hch
    linarith only [hD',hF',hβ]
  have hZ : Measurable Z := (hCat t ht).1
  have hFM : Measurable F := by
    have htOne : t*(1:ℝ)^2<1/4 := by simpa only [one_pow,mul_one] using ht.2
    have heq (X : Ω) : windowCount T X s (fun _ : Fin 1 => Icc 0 s) = F X := by
      simpa only [one_pow, mul_one] using
        moving_edge_one_window_eq_model_count T X ht₀ one_pos htOne
    rw [show F = (fun X => windowCount T X s (fun _ : Fin 1 => Icc 0 s)) from
      funext fun X => (heq X).symm]
    exact (MeasurableEmbedding.natCast (α:=ℝ≥0∞)).measurable_comp_iff.mp
      (windowCount_measurable T MI (g:=g) (n:=n g) (r:=1) (by omega) (by decide) s
        (fun _ => Icc 0 s) (fun _ => measurableSet_Icc) (fun _ => Subset.rfl))
  have hΔ : Integrable (fun X => (Δ X:ℝ)) μ := by
    apply hF.mono'
    · apply AEMeasurable.aestronglyMeasurable
      exact (measurable_of_countable (fun k : ℕ => (k : ℝ))).comp_aemeasurable
        (hFM.sub hZ).aemeasurable
    · exact Eventually.of_forall fun X => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Nat.sub_le (F X) (Z X)
  have hS : 0≤S := (actual_waist_threshold_exact 1 (c g) one_pos hc₀
    (by simpa only [one_mul] using ht.1.trans_lt ht.2)).1.le
  have hr : 0≤r := by unfold r edgeGoodRadius edgeRadius edgeTransition; positivity
  have hsl : 0<s := (moving_edge_physical_sinh_prefix_eq t ht₀ ht.2).1
  have hsS : s≤S := edge_waist_cutoff_physical_le hc₀ ht.1 ht.2
  have hsL : s≤L := by dsimp only [L]; linarith only [hsS,hS,hr]
  have hMarked := hMarked s L L hsl.le hsL le_rfl
  have hENN :
      ENNReal.ofReal (∫ X, (Δ X : ℝ) ∂μ) ≤
        ENNReal.ofReal (C * Real.exp (9 * (L + 1)) * s ^ 2 * (g : ℝ) ^ ((-1 : ℝ) / 2)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hΔ (Eventually.of_forall fun _ => Nat.cast_nonneg _)]
    simp only [ENNReal.ofReal_natCast]
    exact (lintegral_mono fun X => original_moment_catalogue_threshold_loss_le
      AC Cuts W n RG hg hs X hc₀ t ht).trans hMarked
  have hUpper : (∫ X,(Δ X:ℝ) ∂μ) ≤ C*Real.exp (9*(L+1))*s^2*(g:ℝ)^((-1:ℝ)/2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hENN
  have hSsq := physical_waist_sq_le_profile t ht₀ ht.2
  have hBudget' : Real.exp (9*(L+1))*(g:ℝ)^((-1:ℝ)/2)
      ≤ (c g)^2*(g:ℝ)^(-ρ) := hBudget
  change (∫ X,(Δ X:ℝ) ∂μ) ≤ (16*C/κ/(g:ℝ)^ρ)*(∫ X,(F X:ℝ) ∂μ)
  calc
    _ ≤ C*Real.exp (9*(L+1))*s^2*(g:ℝ)^((-1:ℝ)/2) := hUpper
    _ = (C*s^2)*(Real.exp (9*(L+1))*(g:ℝ)^((-1:ℝ)/2)) := by ring
    _ ≤ (C*(4*Ht))*((c g)^2*(g:ℝ)^(-ρ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSsq hC.le) hBudget' (by positivity) (by positivity)
    _ = (16*C/κ/(g:ℝ)^ρ)*((c g)^2*κ*Ht/4) := by
      rw [Real.rpow_neg hg₀.le]
      field_simp [hκ.ne',(Real.rpow_pos_of_pos hg₀ ρ).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hMean (by positivity)

include RG MI in
/-- Uniform relative discard on the original catalogue for every decay exponent below one half. -/
theorem original_moment_catalogue_relative_discard_below_half
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop)
    (ρ : ℝ) (hρ : ρ < 1 / 2) :
    ∃ C : ℝ, 0<C ∧
      OriginalRetainedWindowDiscard n (originalMomentCatalogue AC Cuts W n)
        (fun g => C/(g:ℝ)^ρ) := by
  have hBudget := moment_growing_cut_witness_rate_sharp n hc hclog (1 / 2 - ρ) (sub_pos.mpr hρ)
  apply original_moment_catalogue_relative_discard_of_rate_budget AC Cuts RG MI W n hc hclog ρ
  simpa only [show (-1 : ℝ) / 2 + (1 / 2 - ρ) = -ρ by ring] using hBudget

include RG MI in
/-- The fixed quarter-power specialization used by the existing moment proof. -/
theorem original_moment_catalogue_relative_discard
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    ∃ C : ℝ, 0<C ∧
      OriginalRetainedWindowDiscard n (originalMomentCatalogue AC Cuts W n)
        (fun g => C/(g:ℝ)^((1:ℝ)/4)) :=
  original_moment_catalogue_relative_discard_below_half AC Cuts RG MI W n hc hclog (1 / 4)
    (by norm_num)

end WP.V5.Stage1.LiteralCutTransplant
