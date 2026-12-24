import Papers.WP.Proof.Analysis.Painleve.CCH.ActualCriticalCenteredSeed
import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNativeContinuousPathContinuation

/-! The necessary finite-Bn extension of the same actual continuation theorem.
It does not yet assert an actual critical-segment construction. -/
noncomputable section
namespace WP.Analysis.PainleveCriticalSegment
open Complex Set Filter Metric
open PainlevePositivePrefix PainleveBorel PainleveNativeEnergy PainleveLogEntrance
open PainleveNativeElliptic
open WP.External.PainleveAnalytic
open scoped Topology

lemma finiteTimedNativeRHS_lipschitz {X D : ℝ → ℂ} {t : ℝ} {C B : ℝ}
    (hC : 0 ≤ C) (hX : 1 ≤ ‖X t‖) (hB : 0 ≤ B) (hD : ‖D t‖ ≤ B) :
    LipschitzOnWith ⟨B * (C + 2), by positivity⟩ (prefixTimedNativeRHS X D t)
      (closedBall (0 : PrefixState) C) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  simp only [dist_eq_norm]
  change ‖prefixTimedNativeRHS X D t y - prefixTimedNativeRHS X D t z‖ ≤
    (B * (C + 2)) * ‖y - z‖
  have hyn : ‖y‖ ≤ C := by simpa only [mem_closedBall, dist_zero_right] using hy
  have hzn : ‖z‖ ≤ C := by simpa only [mem_closedBall, dist_zero_right] using hz
  have hdy (j : Fin 2) : ‖y j - z j‖ ≤ ‖y - z‖ := norm_le_pi_norm (y - z) j
  have hy0 : ‖y 0‖ ≤ C := (norm_le_pi_norm y 0).trans hyn
  have hz0 : ‖z 0‖ ≤ C := (norm_le_pi_norm z 0).trans hzn
  have hp : ‖y 0 ^ 2 - z 0 ^ 2‖ ≤ 2 * C * ‖y - z‖ := by
    calc
      _ = ‖(y 0 - z 0) * (y 0 + z 0)‖ := by congr 1; ring
      _ = ‖y 0 - z 0‖ * ‖y 0 + z 0‖ := norm_mul _ _
      _ ≤ ‖y - z‖ * (C + C) := mul_le_mul (hdy 0)
        ((norm_add_le _ _).trans (add_le_add hy0 hz0)) (norm_nonneg _) (norm_nonneg _)
      _ = 2 * C * ‖y - z‖ := by ring
  have hXi : ‖(X t)⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact (inv_le_one₀ (by linarith : 0 < ‖X t‖)).mpr hX
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  fin_cases j
  · change ‖D t * y 1 - D t * z 1‖ ≤ _
    rw [← mul_sub, norm_mul]
    calc
      _ ≤ B * ‖y - z‖ := mul_le_mul hD (hdy 1) (norm_nonneg _) hB
      _ ≤ B * (C + 2) * ‖y - z‖ := by
        have hh := mul_nonneg (mul_nonneg hB (by linarith : 0 ≤ C + 1))
          (norm_nonneg (y - z))
        nlinarith
  · change ‖D t * (y 0 + y 0 ^ 2 / 2 - y 1 / X t + (392 / 625 : ℂ) / X t ^ 4) -
        D t * (z 0 + z 0 ^ 2 / 2 - z 1 / X t + (392 / 625 : ℂ) / X t ^ 4)‖ ≤ _
    have he : D t * (y 0 + y 0 ^ 2 / 2 - y 1 / X t + (392 / 625 : ℂ) / X t ^ 4) -
        D t * (z 0 + z 0 ^ 2 / 2 - z 1 / X t + (392 / 625 : ℂ) / X t ^ 4) =
        D t * ((y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2 - (y 1 - z 1) / X t) := by ring
    rw [he, norm_mul]
    have hh : ‖(y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2 - (y 1 - z 1) / X t‖ ≤
        (C + 2) * ‖y - z‖ := by
      calc
        _ ≤ ‖(y 0 - z 0) + (y 0 ^ 2 - z 0 ^ 2) / 2‖ + ‖(y 1 - z 1) / X t‖ := norm_sub_le _ _
        _ ≤ (‖y 0 - z 0‖ + ‖(y 0 ^ 2 - z 0 ^ 2) / 2‖) + ‖(y 1 - z 1) / X t‖ := by
          gcongr
          exact norm_add_le _ _
        _ = ‖y 0 - z 0‖ + ‖y 0 ^ 2 - z 0 ^ 2‖ / 2 + ‖y 1 - z 1‖ * ‖(X t)⁻¹‖ := by
          rw [norm_div, div_eq_mul_inv (y 1 - z 1), norm_mul]
          norm_num
        _ ≤ ‖y - z‖ + (2 * C * ‖y - z‖) / 2 + ‖y - z‖ * 1 := by
          gcongr
          · exact hdy 0
          · exact hdy 1
        _ = (C + 2) * ‖y - z‖ := by ring
    calc
      _ ≤ B * ((C + 2) * ‖y - z‖) :=
        mul_le_mul hD hh (norm_nonneg _) hB
      _ = B * (C + 2) * ‖y - z‖ := by ring

set_option maxHeartbeats 800000 in
-- Compact-prefix uniqueness and the first-pole argument have nested local derivatives.
/-- A constructed ordinary candidate is the same actual solution on the
whole interval. Its regularity is concluded, not assumed along the path. -/
theorem actual_upper_identify_continuous_path_finite (X D γ V : ℝ → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (hX : Continuous X) (hc : ContinuousOn (candidatePrefixPathJet γ V) (Icc (0 : ℝ) 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, X t / (PainleveNativeActual.action : ℂ) ∈ slitPlane)
    (hXn : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ ‖X t‖)
    (hDn : ∀ t ∈ Icc (0 : ℝ) 1, ‖D t‖ ≤ B)
    (hγn : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ ≤ 7)
    (hcn : ∀ t ∈ Icc (0 : ℝ) 1, ‖candidatePrefixPathJet γ V t‖ ≤ 40)
    (hXd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt X (D t) (Icc (0 : ℝ) 1) t)
    (hcd : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (candidatePrefixPathJet γ V)
        (prefixTimedNativeRHS X D t (candidatePrefixPathJet γ V t)) (Icc (0 : ℝ) 1) t)
    (ha0 : AnalyticAt ℂ (actualNativeSolution .upper) (X 0))
    (h0 : actualPrefixPathJet X 0 = candidatePrefixPathJet γ V 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (actualNativeSolution .upper) (X t) ∧
      actualPrefixPathJet X t = candidatePrefixPathJet γ V t := by
  have hright {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : Icc (0 : ℝ) 1 ∈ 𝓝[Ici t] t :=
    mem_of_superset (Icc_mem_nhdsGE ht.2) (fun u hu => ⟨ht.1.trans hu.1, hu.2⟩)
  have hprefix (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1)
      (hreg : ∀ t ∈ Icc (0 : ℝ) a, AnalyticAt ℂ (actualNativeSolution .upper) (X t)) :
      EqOn (actualPrefixPathJet X) (candidatePrefixPathJet γ V) (Icc (0 : ℝ) a) := by
    have subI : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ha.2
    have hy : ContinuousOn (actualPrefixPathJet X) (Icc (0 : ℝ) a) := by
      intro t ht
      exact ((actualPrefixPathJet_hasDerivWithinAt (hs t (subI ht)) (hreg t ht)
        (hXd t (subI ht))).mono subI).continuousWithinAt
    obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hy
    let C := max C₀ 40
    have hC : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 40) (le_max_right _ _)
    have haC (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
        actualPrefixPathJet X t ∈ closedBall (0 : PrefixState) C := by
      rw [mem_closedBall, dist_zero_right]
      exact (hC₀ t ⟨ht.1, ht.2.le⟩).trans (le_max_left _ _)
    have hcC (t : ℝ) (ht : t ∈ Ico (0 : ℝ) a) :
        candidatePrefixPathJet γ V t ∈ closedBall (0 : PrefixState) C := by
      rw [mem_closedBall, dist_zero_right]
      exact (hcn t (subI ⟨ht.1, ht.2.le⟩)).trans (le_max_right _ _)
    apply ODE_solution_unique_of_mem_Icc_right
      (s := fun _ => closedBall (0 : PrefixState) C)
      (K := ⟨B * (C + 2), by positivity⟩)
      (fun t ht => finiteTimedNativeRHS_lipschitz hC (hXn t (subI ⟨ht.1, ht.2.le⟩)) hB
        (hDn t (subI ⟨ht.1, ht.2.le⟩))) hy
      (fun t ht => (actualPrefixPathJet_hasDerivWithinAt (hs t (subI ⟨ht.1, ht.2.le⟩))
        (hreg t ⟨ht.1, ht.2.le⟩) (hXd t (subI ⟨ht.1, ht.2.le⟩))).mono_of_mem_nhdsWithin
          (hright ⟨ht.1, ht.2.trans_le ha.2⟩)) haC (hc.mono subI)
      (fun t ht => (hcd t (subI ⟨ht.1, ht.2.le⟩)).mono_of_mem_nhdsWithin
        (hright ⟨ht.1, ht.2.trans_le ha.2⟩)) hcC h0
  let good : Set ℝ := {t | AnalyticAt ℂ (actualNativeSolution .upper) (X t)}
  have hg : IsOpen good := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact hX.continuousAt.tendsto.eventually ht.eventually_analyticAt
  have hall : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ good := by
    by_contra hn
    have hne : (Icc (0 : ℝ) 1 \ good).Nonempty := by
      push Not at hn
      obtain ⟨t, ht, hbad⟩ := hn
      exact ⟨t, ht, hbad⟩
    obtain ⟨a, ha⟩ := (isCompact_Icc.diff hg).exists_isLeast hne
    have hai : a ∈ Icc (0 : ℝ) 1 := ha.1.1
    have habad := ha.1.2
    have ha0 : 0 < a := by
      have hn0 : a ≠ 0 := by
        intro he
        apply habad
        simpa only [good, Set.mem_ofPred_eq, he] using ha0
      exact lt_of_le_of_ne hai.1 (Ne.symm hn0)
    have hprior (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hta : t < a) : t ∈ good := by
      by_contra hbad
      have hm := ha.2 (show t ∈ Icc (0 : ℝ) 1 \ good from ⟨ht, hbad⟩)
      linarith
    have hbounded : ∀ᶠ t : ℝ in 𝓝[<] a, ‖actualNativeSolution .upper (X t)‖ ≤ 7 := by
      filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
      have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans hai.2⟩
      have heq := hprefix t htI (fun u hu => hprior u ⟨hu.1, hu.2.trans htI.2⟩
        (hu.2.trans_lt ht.2)) ⟨ht.1.le, le_rfl⟩
      have he0 := congrArg (fun y : PrefixState => y 0) heq
      change actualNativeSolution .upper (X t) = γ t at he0
      rw [he0]
      exact hγn t htI
    have hpunct : Tendsto X (𝓝[<] a) (𝓝[≠] (X a)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ha0] with t ht
      change X t ≠ X a
      intro heq
      have hp := hprior t ⟨ht.1.le, ht.2.le.trans hai.2⟩ ht.2
      apply habad
      simpa only [good, Set.mem_ofPred_eq, heq] using hp
    exact habad (actual_upper_analytic_of_filter_bounded (X a) (hs a hai) X hpunct 7 hbounded)
  intro t ht
  exact ⟨hall t ht, hprefix 1 ⟨by norm_num, le_rfl⟩ hall ht⟩


def criticalCurveState (x : ℂ) (KA KE L : ℝ) (f : PrefixSpace) (t : ℝ) : PrefixState :=
  criticalStateScale KA KE ‖x‖ L (f (prefixProjection t))
def criticalCurveX (x : ℂ) (KA KE L : ℝ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  x + criticalCurveState x KA KE L f t 0
def criticalCurveS (x σ : ℂ) (KA KE L : ℝ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  σ + criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1
def criticalCurveV (x σ : ℂ) (KA KE L : ℝ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  criticalAnchoredRoot σ t (criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1)
def criticalCurveD (x σ : ℂ) (KA KE L : ℝ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  criticalVelocity / criticalCurveV x σ KA KE L f t

lemma criticalCurveState_continuous (x : ℂ) (KA KE L : ℝ) (f : PrefixSpace) :
    Continuous (criticalCurveState x KA KE L f) := by
  apply continuous_pi
  intro j
  fin_cases j
  · change Continuous (fun t => ((KA * L : ℝ) : ℂ) * f (prefixProjection t) 0)
    exact continuous_const.mul ((continuous_apply 0).comp
      (f.continuous.comp prefixProjection_continuous))
  · change Continuous (fun t => ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ) * f (prefixProjection t) 1)
    exact continuous_const.mul ((continuous_apply 1).comp
      (f.continuous.comp prefixProjection_continuous))

lemma criticalCurveX_continuous (x : ℂ) (KA KE L : ℝ) (f : PrefixSpace) :
    Continuous (criticalCurveX x KA KE L f) :=
  continuous_const.add ((continuous_apply 0).comp (criticalCurveState_continuous x KA KE L f))

lemma criticalCurve_state_derivative {x σ : ℂ} {KA KE L : ℝ}
    (hx : 0 < ‖x‖) (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    (f : PrefixSpace) (hfn : ‖f‖ ≤ 1)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (criticalScaledField x σ (criticalEnergyProfile x) KA KE L (t, prefixStateLift f hfn t))
      (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (criticalCurveState x KA KE L f)
      (criticalPhysicalField x σ (criticalEnergyProfile x) t (criticalCurveState x KA KE L f t))
      (Icc (0 : ℝ) 1) t := by
  have hn := hdf ⟨t, ht⟩
  have ha : ((KA * L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have he : ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp : prefixProjection t = ⟨t, ht⟩ := projIcc_of_mem zero_le_one ht
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · have hd := (hasDerivWithinAt_pi.mp hn (0 : Fin 2)).const_mul ((KA * L : ℝ) : ℂ)
    convert hd using 1
    · rfl
    · dsimp only [criticalScaledField, prefixStateLift]
      rw [← hp]
      change _ = ((KA * L : ℝ) : ℂ) * (_ / ((KA * L : ℝ) : ℂ))
      exact (mul_div_cancel₀ _ ha).symm
  · have hd := (hasDerivWithinAt_pi.mp hn (1 : Fin 2)).const_mul
      ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ)
    convert hd using 1
    · rfl
    · dsimp only [criticalScaledField, prefixStateLift]
      rw [← hp]
      change _ = ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ) * (_ / ((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ))
      exact (mul_div_cancel₀ _ he).symm

set_option maxHeartbeats 800000 in
-- The derivative follows the exact squared root and centered energy identity.
lemma criticalCurve_candidate_system {x σ : ℂ} {KA KE L : ℝ}
    (hx : 0 < ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    (f : PrefixSpace) (hfn : ‖f‖ ≤ 1)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (criticalScaledField x σ (criticalEnergyProfile x) KA KE L (t, prefixStateLift f hfn t))
      (Icc (0 : ℝ) 1) t)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
        criticalReferenceRoot σ t ^ 2‖ ≤ 1 / 4)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖prefixRootFactor ((criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
        criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (criticalCurveX x KA KE L f)
      (criticalCurveD x σ KA KE L f t) (Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (criticalCurveS x σ KA KE L f)
      (criticalVelocity * (-2 * criticalCurveV x σ KA KE L f t / criticalCurveX x KA KE L f t +
        (784 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4)) (Icc (0 : ℝ) 1) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt
      (candidatePrefixPathJet criticalCoordinate (criticalCurveV x σ KA KE L f))
      (prefixTimedNativeRHS (criticalCurveX x KA KE L f) (criticalCurveD x σ KA KE L f) t
        (candidatePrefixPathJet criticalCoordinate (criticalCurveV x σ KA KE L f) t))
      (Icc (0 : ℝ) 1) t := by
  have hdstate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    criticalCurve_state_derivative hx hKA hKE hL f hfn hdf ht
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (criticalCurveX x KA KE L f) (criticalCurveD x σ KA KE L f t)
        (Icc (0 : ℝ) 1) t :=
    (hasDerivWithinAt_pi.mp (hdstate t ht) (0 : Fin 2)).const_add x
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (criticalCurveS x σ KA KE L f)
        (criticalVelocity * (-2 * criticalCurveV x σ KA KE L f t / criticalCurveX x KA KE L f t +
          (784 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4)) (Icc (0 : ℝ) 1) t := by
    have hd := ((criticalEnergyProfile_hasDerivAt x ht).hasDerivWithinAt.add
      (hasDerivWithinAt_pi.mp (hdstate t ht) (1 : Fin 2))).const_add σ
    convert hd using 1
    · funext u
      dsimp only [criticalCurveS, Pi.add_apply]
      ring
    · change criticalVelocity * (-2 * criticalCurveV x σ KA KE L f t /
        criticalCurveX x KA KE L f t + (784 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4) =
        -2 * criticalVelocity * criticalReferenceRoot 0 t / x +
          criticalVelocity * (-2 * (criticalCurveV x σ KA KE L f t /
            criticalCurveX x KA KE L f t - criticalReferenceRoot 0 t / x) +
              (784 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4)
      ring
  refine ⟨hX, hS, ?_⟩
  intro t ht
  have hrD := criticalReferenceRoot_time_differentiable hσ hsector ht
  have hrp := (criticalReferenceRoot_weight_bounds hσ hsector ht).1
  have hw := criticalWeight_pos (t := t) hσ
  have hrn : criticalReferenceRoot σ t ≠ 0 := norm_pos_iff.mp (by linarith)
  have hvl := (criticalAnchoredRoot_weight_bounds hσ hsector ht (hf t ht)).1
  have hVn : criticalCurveV x σ KA KE L f t ≠ 0 := by
    change criticalAnchoredRoot σ t
      (criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) ≠ 0
    exact norm_pos_iff.mp (by linarith)
  have hEdiff := (hasDerivWithinAt_pi.mp (hdstate t ht) (1 : Fin 2)).differentiableWithinAt
  have hGdiff : DifferentiableWithinAt ℝ (criticalEnergyProfile x) (Icc (0 : ℝ) 1) t :=
    (criticalEnergyProfile_hasDerivAt x ht).differentiableAt.differentiableWithinAt
  have hQdiff : DifferentiableWithinAt ℝ
      (fun u => 1 + (criticalEnergyProfile x u + criticalCurveState x KA KE L f u 1) /
        criticalReferenceRoot σ u ^ 2) (Icc (0 : ℝ) 1) t :=
    (differentiableWithinAt_const (1 : ℂ)).add
      ((hGdiff.add hEdiff).div
        (hrD.differentiableWithinAt.pow 2) (pow_ne_zero 2 hrn))
  have hreal : 0 < (1 + (criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
      criticalReferenceRoot σ t ^ 2).re := by
    have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans (hq t ht))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hVdiff : DifferentiableWithinAt ℝ (criticalCurveV x σ KA KE L f)
      (Icc (0 : ℝ) 1) t :=
    by
      have hd := hrD.differentiableWithinAt.mul
        ((Complex.differentiableAt_sqrt (Or.inl hreal)).restrictScalars ℝ
          |>.comp_differentiableWithinAt t hQdiff)
      convert hd using 1
      funext u
      simp only [criticalCurveV, criticalAnchoredRoot, prefixAnchoredRoot,
        prefixRootFactor, one_mul, Pi.mul_apply, Function.comp_apply]
  have hv := hVdiff.hasDerivWithinAt
  have hγ := (criticalCoordinate_hasDerivAt t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      criticalCurveV x σ KA KE L f u ^ 2 = criticalCurveS x σ KA KE L f u +
        criticalCoordinate u ^ 2 + criticalCoordinate u ^ 3 / 3 := by
    have hh := criticalAnchoredRoot_square hσ hsector hu
      (criticalEnergyProfile x u + criticalCurveState x KA KE L f u 1)
    dsimp only [criticalCurveV, criticalCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hcubic := (((hS t ht).add (hγ.pow 2)).add ((hγ.pow 3).div_const 3)).congr_of_mem
    (fun u hu => hsq u hu) ht
  have heq := (uniqueDiffOn_Icc_zero_one t ht).eq_deriv (Icc (0 : ℝ) 1) (hv.pow 2) hcubic
  have hvel : derivWithin (criticalCurveV x σ KA KE L f) (Icc (0 : ℝ) 1) t =
      criticalCurveD x σ KA KE L f t * (criticalCoordinate t + criticalCoordinate t ^ 2 / 2 -
        criticalCurveV x σ KA KE L f t / criticalCurveX x KA KE L f t +
          (392 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4) := by
    apply mul_left_cancel₀ hVn
    have hcancel : criticalCurveV x σ KA KE L f t *
        criticalCurveD x σ KA KE L f t = criticalVelocity := by
      unfold criticalCurveD
      field_simp
    change _ = criticalCurveV x σ KA KE L f t * (criticalCurveD x σ KA KE L f t * _)
    rw [← mul_assoc, hcancel]
    linear_combination heq / 2
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt criticalCoordinate
      (criticalCurveD x σ KA KE L f t * criticalCurveV x σ KA KE L f t) (Icc (0 : ℝ) 1) t
    convert hγ using 1
    unfold criticalCurveD
    field_simp
  · change HasDerivWithinAt (criticalCurveV x σ KA KE L f)
      (criticalCurveD x σ KA KE L f t * (criticalCoordinate t + criticalCoordinate t ^ 2 / 2 -
        criticalCurveV x σ KA KE L f t / criticalCurveX x KA KE L f t +
          (392 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4)) (Icc (0 : ℝ) 1) t
    exact hv.congr_deriv hvel

lemma critical_initial_zero_reference :
    criticalReferenceRoot 0 0 = prefixReferenceRoot 2 0 1 := by
  have hc : criticalCoordinate 0 = prefixCoordinate 2 1 := by
    rw [PainlevePositivePrefix.prefix_final_coordinate]
    norm_num [criticalCoordinate, criticalA]
    ring
  rw [criticalReferenceRoot, hc]
  exact (PainleveLongPartial.prefixR_two 0 1).symm

lemma equal_of_square_of_close_reference {u v r : ℂ} (he : u ^ 2 = v ^ 2)
    (hclose : ‖u - r‖ + ‖v - r‖ < 2 * ‖r‖) : u = v := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
  · exact h
  · have hi : 2 * r = (r - u) + (r - v) := by rw [h]; ring
    have hn := norm_add_le (r - u) (r - v)
    rw [← hi, norm_mul] at hn
    norm_num only [Complex.norm_ofNat] at hn
    rw [norm_sub_rev r u, norm_sub_rev r v] at hn
    linarith

lemma criticalCurveState_half_bounds {x : ℂ} {KA KE L : ℝ}
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    {f : PrefixSpace} (hf : ‖f‖ ≤ 1 / 2) (t : ℝ) :
    ‖criticalCurveState x KA KE L f t 0‖ ≤ KA * L / 2 ∧
      ‖criticalCurveState x KA KE L f t 1‖ ≤ KE * L / (2 * ‖x‖ ^ 2) := by
  have hnorm (j : Fin 2) : ‖f (prefixProjection t) j‖ ≤ 1 / 2 :=
    (norm_le_pi_norm _ j).trans ((f.norm_coe_le_norm _).trans hf)
  constructor
  · change ‖((KA * L : ℝ) : ℂ) * f (prefixProjection t) 0‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos hKA hL)]
    nlinarith [mul_le_mul_of_nonneg_left (hnorm 0) (mul_pos hKA hL).le]
  · change ‖((KE * L / ‖x‖ ^ 2 : ℝ) : ℂ) * f (prefixProjection t) 1‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (hnorm 1)
      (show 0 ≤ KE * L / ‖x‖ ^ 2 by positivity)
    calc
      _ ≤ KE * L / ‖x‖ ^ 2 * (1 / 2) := hh
      _ = _ := by ring

lemma criticalCurve_native_geometry {x : ℂ} {KA KE L : ℝ}
    (hx : 4 ≤ ‖x‖) (hIm : x.im ≤ -‖x‖ / 2)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L)
    (hA : KA * L ≤ ‖x‖ / 2) {f : PrefixSpace} (hf : ‖f‖ ≤ 1 / 2) (t : ℝ) :
    criticalCurveX x KA KE L f t / (PainleveNativeActual.action : ℂ) ∈ slitPlane ∧
      1 ≤ ‖criticalCurveX x KA KE L f t‖ := by
  have hnorm := (criticalCurveState_half_bounds (x := x) hKA hKE hL hf t).1
  have hAn : ‖criticalCurveState x KA KE L f t 0‖ ≤ ‖x‖ / 4 := by linarith
  have hi : (criticalCurveX x KA KE L f t).im < 0 := by
    have hh := (le_abs_self _).trans (Complex.abs_im_le_norm (criticalCurveState x KA KE L f t 0))
    dsimp only [criticalCurveX]
    rw [Complex.add_im]
    linarith
  refine ⟨Or.inr ?_, ?_⟩
  · rw [Complex.div_ofReal_im]
    exact div_ne_zero hi.ne PainleveNativeActual.action_pos.ne'
  · have hh := norm_sub_norm_le x (-criticalCurveState x KA KE L f t 0)
    rw [norm_neg, sub_neg_eq_add] at hh
    change 1 ≤ ‖x + criticalCurveState x KA KE L f t 0‖
    linarith

lemma criticalCurveV_norm_upper {x σ : ℂ} {KA KE L : ℝ}
    (hσ : 0 < ‖σ‖) (hσ1 : ‖σ‖ ≤ 1) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (f : PrefixSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hf : ‖prefixRootFactor ((criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
      criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4) :
    ‖criticalCurveV x σ KA KE L f t‖ ≤ 12 := by
  have hh := (criticalAnchoredRoot_weight_bounds hσ hsector ht hf).2
  have hw := criticalWeight_sq (t := t) hσ
  have hc := criticalCoordinate_norm_le ht
  change ‖criticalAnchoredRoot σ t _‖ ≤ _
  have hw3 : criticalWeight ‖σ‖ t ≤ 3 := by
    nlinarith [criticalWeight_pos (t := t) hσ, norm_nonneg (criticalCoordinate t)]
  linarith

lemma critical_initial_sheet_identification {x σ E V S : ℂ}
    (hx : 1000000000000 ≤ ‖x‖) (hσ : 0 < ‖σ‖) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hV : ‖V - criticalReferenceRoot 0 0‖ ≤ 601000 / ‖x‖)
    (hVsq : V ^ 2 = nativeCubic (criticalCoordinate 0) S)
    (hS : S = σ + (criticalEnergyProfile x 0 + E)) (hSn : ‖S‖ ≤ 30010 / ‖x‖)
    (hf : ‖prefixRootFactor ((criticalEnergyProfile x 0 + E) /
      criticalReferenceRoot σ 0 ^ 2) - 1‖ ≤ 1 / 4) :
    V = criticalAnchoredRoot σ 0 (criticalEnergyProfile x 0 + E) := by
  have hxp : 0 < ‖x‖ := by linarith
  have hRootSq := criticalAnchoredRoot_square hσ hsector (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (criticalEnergyProfile x 0 + E)
  have heq : V ^ 2 = criticalAnchoredRoot σ 0 (criticalEnergyProfile x 0 + E) ^ 2 := by
    rw [hRootSq, ← hS, hVsq]
  have h0 : (1 / 20 : ℝ) ≤ ‖criticalReferenceRoot 0 0‖ := by
    rw [critical_initial_zero_reference]
    exact prefix_reference_norm_lower 2 (by norm_num) (by norm_num)
  have hw := criticalWeight_sq (t := 0) hσ
  have hγ : ‖criticalCoordinate 0‖ ^ 2 = 2 / 9 := by
    rw [criticalCoordinate_norm_sq]
    norm_num [criticalA]
  have hwl : (1 / 3 : ℝ) ≤ criticalWeight ‖σ‖ 0 := by
    nlinarith [criticalWeight_pos (t := 0) hσ]
  have hR := criticalAnchoredRoot_zero_neighbour hσ hsector
    (by norm_num : (0 : ℝ) ∈ Icc 0 1) hf
  rw [← hS] at hR
  have hRc : ‖criticalAnchoredRoot σ 0 (criticalEnergyProfile x 0 + E) -
      criticalReferenceRoot 0 0‖ ≤ 360120 / ‖x‖ := by
    apply hR.trans
    calc
      _ ≤ 4 * (30010 / ‖x‖) / (1 / 3) :=
        div_le_div₀ (by positivity) (by gcongr) (by norm_num) hwl
      _ = _ := by ring
  apply equal_of_square_of_close_reference (r := criticalReferenceRoot 0 0) heq
  have hs : (961120 : ℝ) / ‖x‖ < 1 / 10 := (div_lt_iff₀ hxp).mpr (by linarith)
  have he : 601000 / ‖x‖ + 360120 / ‖x‖ = (961120 : ℝ) / ‖x‖ := by ring
  linarith

set_option maxHeartbeats 800000 in
-- The only actual regularity input is the genuine ordinary initial jet.
theorem actual_critical_curve_identification {x σ : ℂ} {KA KE L : ℝ}
    (hx : 4 ≤ ‖x‖) (hIm : x.im ≤ -‖x‖ / 2)
    (hσ : 0 < ‖σ‖) (hσ1 : ‖σ‖ ≤ 1) (hsector : ‖σ‖ ≤ 2 * σ.im)
    (hKA : 0 < KA) (hKE : 0 < KE) (hL : 0 < L) (hA : KA * L ≤ ‖x‖ / 2)
    (f : PrefixSpace) (hfn : ‖f‖ ≤ 1) (hhalf : ‖f‖ ≤ 1 / 2)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (criticalScaledField x σ (criticalEnergyProfile x) KA KE L (t, prefixStateLift f hfn t))
      (Icc (0 : ℝ) 1) t)
    (hq : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
        criticalReferenceRoot σ t ^ 2‖ ≤ 1 / 4)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖prefixRootFactor ((criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1) /
        criticalReferenceRoot σ t ^ 2) - 1‖ ≤ 1 / 4)
    (ha0 : AnalyticAt ℂ (actualNativeSolution .upper) (criticalCurveX x KA KE L f 0))
    (h0v : actualNativeSolution .upper (criticalCurveX x KA KE L f 0) = criticalCoordinate 0)
    (h0d : deriv (actualNativeSolution .upper) (criticalCurveX x KA KE L f 0) =
      criticalCurveV x σ KA KE L f 0) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (actualNativeSolution .upper) (criticalCurveX x KA KE L f t) ∧
      actualNativeSolution .upper (criticalCurveX x KA KE L f t) = criticalCoordinate t ∧
      deriv (actualNativeSolution .upper) (criticalCurveX x KA KE L f t) =
        criticalCurveV x σ KA KE L f t ∧
      actualNativeEnergy .upper (criticalCurveX x KA KE L f t) = criticalCurveS x σ KA KE L f t ∧
      criticalCurveX x KA KE L f t = criticalCurveX x KA KE L f 0 +
        ∫ u in (0 : ℝ)..t, criticalCurveD x σ KA KE L f u ∧
      criticalCurveS x σ KA KE L f t = criticalCurveS x σ KA KE L f 0 +
        ∫ u in (0 : ℝ)..t, criticalVelocity *
          (-2 * criticalCurveV x σ KA KE L f u / criticalCurveX x KA KE L f u +
            (784 / 625 : ℂ) / criticalCurveX x KA KE L f u ^ 4) := by
  have hxp : 0 < ‖x‖ := by linarith
  obtain ⟨hXd, hSd, hcd⟩ := criticalCurve_candidate_system hxp hσ hsector hKA hKE hL f hfn hdf hq hf
  have hgeom (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :=
    criticalCurve_native_geometry hx hIm hKA hKE hL hA hhalf t
  have hc : ContinuousOn
      (candidatePrefixPathJet criticalCoordinate (criticalCurveV x σ KA KE L f))
      (Icc (0 : ℝ) 1) := fun t ht => (hcd t ht).continuousWithinAt
  have hVc : ContinuousOn (criticalCurveV x σ KA KE L f) (Icc (0 : ℝ) 1) :=
    fun t ht => (hasDerivWithinAt_pi.mp (hcd t ht) (1 : Fin 2)).continuousWithinAt
  have hVn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : criticalCurveV x σ KA KE L f t ≠ 0 := by
    have hw := criticalWeight_pos (t := t) hσ
    have hh := (criticalAnchoredRoot_weight_bounds hσ hsector ht (hf t ht)).1
    change criticalAnchoredRoot σ t _ ≠ 0
    exact norm_pos_iff.mp (by linarith)
  have hDn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖criticalCurveD x σ KA KE L f t‖ ≤ 8 / Real.sqrt ‖σ‖ := by
    rw [criticalCurveD, norm_div, criticalVelocity_norm]
    exact critical_speed_over_root_bound hσ hsector ht (hf t ht)
  have hcn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖candidatePrefixPathJet criticalCoordinate (criticalCurveV x σ KA KE L f) t‖ ≤ 40 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j
    · change ‖criticalCoordinate t‖ ≤ 40
      linarith [criticalCoordinate_norm_le ht]
    · change ‖criticalCurveV x σ KA KE L f t‖ ≤ 40
      linarith [criticalCurveV_norm_upper hσ hσ1 hsector f ht (hf t ht)]
  have h0 : actualPrefixPathJet (criticalCurveX x KA KE L f) 0 =
      candidatePrefixPathJet criticalCoordinate (criticalCurveV x σ KA KE L f) 0 := by
    ext j
    fin_cases j
    · exact h0v
    · exact h0d
  have hmatch := actual_upper_identify_continuous_path_finite
    (criticalCurveX x KA KE L f) (criticalCurveD x σ KA KE L f)
    criticalCoordinate (criticalCurveV x σ KA KE L f) (by positivity)
    (criticalCurveX_continuous x KA KE L f) hc (fun t ht => (hgeom t ht).1)
    (fun t ht => (hgeom t ht).2) hDn
    (fun t ht => (criticalCoordinate_norm_le ht).trans (by norm_num))
    hcn hXd hcd ha0 h0
  have hXc := (criticalCurveX_continuous x KA KE L f).continuousOn (s := Icc (0 : ℝ) 1)
  have hXn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : criticalCurveX x KA KE L f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hgeom t ht).2)
  have hDc : ContinuousOn (criticalCurveD x σ KA KE L f) (Icc (0 : ℝ) 1) :=
    continuousOn_const.div hVc hVn
  have hEc : ContinuousOn (fun t => criticalVelocity *
      (-2 * criticalCurveV x σ KA KE L f t / criticalCurveX x KA KE L f t +
        (784 / 625 : ℂ) / criticalCurveX x KA KE L f t ^ 4)) (Icc (0 : ℝ) 1) :=
    continuousOn_const.mul (((continuousOn_const.mul hVc).div hXc hXn).add
      (continuousOn_const.div (hXc.pow 4) (fun t ht => pow_ne_zero 4 (hXn t ht))))
  have hXI := prefix_integral_of_within _ _ hXc hDc hXd
  have hSI := prefix_integral_of_within _ _ (fun t ht => (hSd t ht).continuousWithinAt) hEc hSd
  intro t ht
  have hm := hmatch t ht
  have hval := congrArg (fun Y : PrefixState => Y 0) hm.2
  have hvel := congrArg (fun Y : PrefixState => Y 1) hm.2
  change actualNativeSolution .upper (criticalCurveX x KA KE L f t) = criticalCoordinate t at hval
  change deriv (actualNativeSolution .upper) (criticalCurveX x KA KE L f t) =
    criticalCurveV x σ KA KE L f t at hvel
  have he : actualNativeEnergy .upper (criticalCurveX x KA KE L f t) =
      criticalCurveS x σ KA KE L f t := by
    unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
    rw [hval, hvel]
    have hh := criticalAnchoredRoot_square hσ hsector ht
      (criticalEnergyProfile x t + criticalCurveState x KA KE L f t 1)
    dsimp only [criticalCurveV, criticalCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  exact ⟨hm.1, hval, hvel, he, hXI t ht, hSI t ht⟩

/-- A concluded whole ordinary critical piece on the same actual solution.
This predicate is not an existence or continuation input. -/
def IsActualCriticalPiece (x s : ℂ) (p : Fin 3 → PrefixSpace) (f : PrefixSpace) : Prop :=
  let σ := criticalSigma x s
  let KA := criticalTimeConstant
  let KE := criticalEnergyConstant
  let L := criticalLogRadius ‖x‖
  ‖f‖ ≤ 1 / 2 ∧
    criticalCurveX x KA KE L f 0 = prefixCurveX x (p 2) 1 ∧
    criticalCurveS x σ KA KE L f 0 = prefixCurveS s x (p 2) 1 ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticAt ℂ (actualNativeSolution .upper) (criticalCurveX x KA KE L f t) ∧
      actualNativeSolution .upper (criticalCurveX x KA KE L f t) = criticalCoordinate t ∧
      deriv (actualNativeSolution .upper) (criticalCurveX x KA KE L f t) =
        criticalCurveV x σ KA KE L f t ∧
      actualNativeEnergy .upper (criticalCurveX x KA KE L f t) = criticalCurveS x σ KA KE L f t ∧
      criticalCurveX x KA KE L f t = criticalCurveX x KA KE L f 0 +
        ∫ u in (0 : ℝ)..t, criticalCurveD x σ KA KE L f u ∧
      criticalCurveS x σ KA KE L f t = criticalCurveS x σ KA KE L f 0 +
        ∫ u in (0 : ℝ)..t, criticalVelocity *
          (-2 * criticalCurveV x σ KA KE L f u / criticalCurveX x KA KE L f u +
            (784 / 625 : ℂ) / criticalCurveX x KA KE L f u ^ 4) ∧
      ‖criticalCurveX x KA KE L f t - x‖ ≤ KA * L / 2 ∧
      ‖criticalCurveS x σ KA KE L f t - (σ + criticalEnergyProfile x t)‖ ≤
        KE * L / (2 * ‖x‖ ^ 2)

set_option maxHeartbeats 1600000 in
-- The actual three-piece endpoint supplies both the centered seed and its sheet.
theorem exists_actual_critical_from_prefix : ∃ δ T : ℝ, 0 < δ ∧ 0 < T ∧
    ∀ s x : ℂ, 0 ≤ s.im → ‖s‖ ≤ δ → T ≤ ‖x‖ → ‖x * s‖ ≤ 10 →
      x.im ≤ -‖x‖ / 2 → 4 / ‖x‖ ≤ ‖criticalSigma x s‖ →
      ‖criticalSigma x s‖ ≤ 32 / ‖x‖ → ‖criticalSigma x s‖ ≤ 2 * (criticalSigma x s).im →
      ∀ p : Fin 3 → PrefixSpace,
        p 0 ⟨0, by norm_num⟩ = 0 →
        p 1 ⟨0, by norm_num⟩ = p 0 ⟨1, by norm_num⟩ →
        p 2 ⟨0, by norm_num⟩ = p 1 ⟨1, by norm_num⟩ →
        (∀ i, ‖p i‖ ≤ 30000 ∧ IsActualPrefixPiece i s x (p i ⟨0, by norm_num⟩) (p i)) →
        ∃ f : PrefixSpace, IsActualCriticalPiece x s p f := by
  obtain ⟨δ₀, T₀, hδ₀, hT₀, hseed⟩ := exists_actual_centered_prefix_seed_bounds
  obtain ⟨δ₁, T₁, hδ₁, hT₁, hvel⟩ := exists_prefix_velocity_zero_bound
  obtain ⟨T₂, _, hflow⟩ := exists_uniform_centered_critical_flow
  obtain ⟨T₃, _, hgeom⟩ := exists_critical_numeric_threshold
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 4)
  let δ := min δ₀ (min δ₁ (1 / 200))
  let T := max T₀ (max T₁ (max T₂ T₃))
  have hδ : 0 < δ := lt_min hδ₀ (lt_min hδ₁ (by norm_num))
  have hT : 0 < T := hT₀.trans_le (le_max_left _ _)
  refine ⟨δ, T, hδ, hT, ?_⟩
  intro s x hsIm hs hx hxs hIm hσlo hσhi hsector p hp0 hj0 hj1 hq
  have hx₀ : T₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hx₁ : T₁ ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₂ : T₂ ≤ ‖x‖ := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hx₃ : T₃ ≤ ‖x‖ := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hs₀ : ‖s‖ ≤ δ₀ := hs.trans (min_le_left _ _)
  have hs₁ : ‖s‖ ≤ δ₁ := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hss : ‖s‖ ≤ 1 / 200 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hρbig, hL, _, hAtube, _, _, _⟩ := hgeom ‖x‖ hx₃
  have hxp : 0 < ‖x‖ := by linarith
  have hσ : 0 < ‖criticalSigma x s‖ := lt_of_lt_of_le (by positivity) hσlo
  have hσ1 : ‖criticalSigma x s‖ ≤ 1 := hσhi.trans ((div_le_one hxp).mpr (by linarith))
  have hKA : 0 < criticalTimeConstant := by norm_num [criticalTimeConstant]
  have hKE : 0 < criticalEnergyConstant := by norm_num [criticalEnergyConstant]
  have hLp : 0 < criticalLogRadius ‖x‖ := by linarith
  let σ := criticalSigma x s
  let KA := criticalTimeConstant
  let KE := criticalEnergyConstant
  let L := criticalLogRadius ‖x‖
  let A := prefixCurveState (p 2) 1 0
  let Sp := prefixCurveS s x (p 2) 1
  let E := Sp - (σ + criticalEnergyProfile x 0)
  have hAn : ‖A‖ ≤ 30000 := (norm_le_pi_norm _ 0).trans
    ((prefixCurveState_norm (p 2) 1).trans (hq 2).1)
  have hEn : ‖E‖ ≤ 3000000000 / ‖x‖ ^ 2 :=
    hseed s x hsIm hs₀ hx₀ hxs p hp0 hj0 hj1 hq
  obtain ⟨f, hfn, hhalf, hinit, hdf, hfac⟩ := hflow x σ (criticalEnergyProfile x) A E hx₂
    hσlo hσhi hsector
    (fun t ht => (criticalEnergyProfile_hasDerivAt x ht).continuousAt.continuousWithinAt)
    (fun t ht => criticalEnergyProfile_bound x ht) hAn hEn
  have hstate0 : criticalCurveState x KA KE L f 0 = ![A, E] := by
    change criticalStateScale KA KE ‖x‖ L (f (prefixProjection 0)) = _
    rw [show prefixProjection 0 = ⟨0, by norm_num⟩ from projIcc_of_mem zero_le_one (by norm_num),
      hinit]
    exact (criticalStateScale_inverse hKA hKE hxp hLp _).1
  have hX0 : criticalCurveX x KA KE L f 0 = prefixCurveX x (p 2) 1 := by
    dsimp only [criticalCurveX]
    rw [hstate0]
    rfl
  have hS0 : criticalCurveS x σ KA KE L f 0 = Sp := by
    dsimp only [criticalCurveS]
    rw [hstate0]
    change σ + criticalEnergyProfile x 0 + E = Sp
    dsimp only [E]
    ring
  have hqcurve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hfac t ht).1
  have hfcurve (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) := (hfac t ht).2
  have hf0 : ‖prefixRootFactor ((criticalEnergyProfile x 0 + E) /
      criticalReferenceRoot σ 0 ^ 2) - 1‖ ≤ 1 / 4 := by
    have hh := hfcurve 0 (by norm_num)
    change ‖prefixRootFactor ((criticalEnergyProfile x 0 +
      criticalCurveState x KA KE L f 0 1) / criticalReferenceRoot σ 0 ^ 2) - 1‖ ≤ 1 / 4 at hh
    simpa only [hstate0, Matrix.cons_val_one, Matrix.cons_val_zero] using hh
  let Vp := prefixCurveV 2 s x (p 2) 1
  have hVp : ‖Vp - criticalReferenceRoot 0 0‖ ≤ 601000 / ‖x‖ := by
    rw [critical_initial_zero_reference]
    exact hvel s x hsIm hs₁ hx₁ hxs 2 (p 2) (hq 2).1 1 (by norm_num)
  have hcoord : prefixCoordinate 2 1 = criticalCoordinate 0 := by
    rw [prefix_final_coordinate]
    norm_num [criticalCoordinate, criticalA]
    ring
  have hVsq : Vp ^ 2 = nativeCubic (criticalCoordinate 0) Sp := by
    have hh := prefixAnchoredRoot_actual_cubic 2 (norm_pos_iff.mp hxp) hss
      (by norm_num : (1 : ℝ) ∈ Icc 0 1) (prefixCurveState (p 2) 1 1)
    dsimp only [Vp, prefixCurveV, Sp, prefixCurveS]
    rw [hh, hcoord]
  have hSpn : ‖Sp‖ ≤ 30010 / ‖x‖ := by
    have hsn : ‖s‖ ≤ 10 / ‖x‖ := by
      rw [norm_mul] at hxs
      exact (le_div_iff₀ hxp).mpr (by nlinarith)
    have hBn : ‖prefixCurveState (p 2) 1 1‖ ≤ 30000 :=
      (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm (p 2) 1).trans (hq 2).1)
    calc
      _ ≤ ‖s‖ + ‖prefixCurveState (p 2) 1 1 / x‖ := norm_add_le _ _
      _ ≤ 10 / ‖x‖ + 30000 / ‖x‖ := by rw [norm_div]; gcongr
      _ = _ := by ring
  have hSp : Sp = σ + (criticalEnergyProfile x 0 + E) := by dsimp only [E]; ring
  have hsheet := critical_initial_sheet_identification hρbig hσ hsector hVp hVsq hSp hSpn hf0
  obtain ⟨ha, hh, hv⟩ := actual_prefix_piece_end_jet (hq 2).2
  have ha0 : AnalyticAt ℂ (actualNativeSolution .upper) (criticalCurveX x KA KE L f 0) := by
    rw [hX0]
    simpa only [prefixCurveX, prefixCurveState_at _ (by norm_num : (1 : ℝ) ∈ Icc 0 1)] using ha
  have hh0 : actualNativeSolution .upper (criticalCurveX x KA KE L f 0) = criticalCoordinate 0 := by
    rw [hX0]
    exact ((hq 2).2.2.2 1 (by norm_num)).2.1.trans hcoord
  have hv0 : deriv (actualNativeSolution .upper) (criticalCurveX x KA KE L f 0) =
      criticalCurveV x σ KA KE L f 0 := by
    rw [hX0]
    have hv' := ((hq 2).2.2.2 1 (by norm_num)).2.2.1
    change deriv (actualNativeSolution .upper) (prefixCurveX x (p 2) 1) = Vp at hv'
    rw [hv', hsheet]
    dsimp only [criticalCurveV]
    rw [hstate0]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, σ]
  have hmatch := actual_critical_curve_identification (by linarith : 4 ≤ ‖x‖) hIm hσ hσ1 hsector
    hKA hKE hLp hAtube f hfn hhalf hdf hqcurve hfcurve ha0 hh0 hv0
  refine ⟨f, hhalf, hX0, hS0, ?_⟩
  intro t ht
  obtain ⟨hat, hht, hvt, hst, hXI, hSI⟩ := hmatch t ht
  have hb := criticalCurveState_half_bounds (x := x) hKA hKE hLp hhalf t
  refine ⟨hat, hht, hvt, hst, hXI, hSI, ?_, ?_⟩
  · simpa only [criticalCurveX, add_sub_cancel_left] using hb.1
  · simpa only [criticalCurveS, add_sub_cancel_left] using hb.2

open PainleveEntranceEnergy PainleveEntranceSequence PainleveNote9FullDomain

/-- The same original-index entrance producer supplies all thresholds and
all four genuine pieces. No shifted sequence, global regularity hypothesis,
critical trajectory hypothesis or numerical Stokes value is added. -/
theorem exists_actual_positive_critical_segment :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ,
      (∀ n, x n = windowPoint n (w n)) ∧ Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      Tendsto (fun n => x n * actualNativeEnergy .upper (x n))
        atTop (𝓝 entranceEnergyCoefficient) ∧
      ∀ n, N ≤ n → ∃ (p : Fin 3 → PrefixSpace) (f : PrefixSpace),
        p 0 ⟨0, by norm_num⟩ = 0 ∧
        p 1 ⟨0, by norm_num⟩ = p 0 ⟨1, by norm_num⟩ ∧
        p 2 ⟨0, by norm_num⟩ = p 1 ⟨1, by norm_num⟩ ∧
        (∀ i, ‖p i‖ ≤ 30000 ∧ IsActualPrefixPiece i (actualNativeEnergy .upper (x n)) (x n)
          (p i ⟨0, by norm_num⟩) (p i)) ∧
        IsActualCriticalPiece (x n) (actualNativeEnergy .upper (x n)) p f ∧
        actualNativeSolution .upper
          (criticalCurveX (x n) criticalTimeConstant criticalEnergyConstant
            (criticalLogRadius ‖x n‖) f 1) = -1 - I := by
  obtain ⟨δ, T, hδ, _, hCritical⟩ := exists_actual_critical_from_prefix
  obtain ⟨Tp, _, hTriple⟩ := exists_actual_three_piece_at_entrance
  obtain ⟨w, x, N₀, hx, _hfallback, hroot, hw, hd, hnorm, he, _hi, h24⟩ :=
    exists_actual_entrance_assumption24
  have hs0 : Tendsto (fun n => actualNativeEnergy .upper (x n)) atTop (𝓝 0) := by
    simpa only [hx] using PainleveInitialMatching.actual_energy_zero w hw
  have hv : ∀ᶠ n in atTop, 0 < (deriv (actualNativeSolution .upper) (x n)).im := by
    have hc : 0 < entranceSlope.im := by simp [entranceSlope, Complex.div_im]
    exact (Complex.continuous_im.continuousAt.tendsto.comp hd).eventually_const_lt hc
  have hsSmall : ∀ᶠ n in atTop, ‖actualNativeEnergy .upper (x n)‖ ≤ min δ (1 / 200) := by
    have hh : ∀ᶠ n in atTop, ‖actualNativeEnergy .upper (x n)‖ < min δ (1 / 200) :=
      hs0.norm.eventually_lt_const
        (by simpa using lt_min hδ (by norm_num : (0 : ℝ) < 1 / 200))
    exact hh.mono (fun _ h => h.le)
  have hσ : ∀ᶠ n in atTop,
      4 / ‖x n‖ ≤ ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤ 32 / ‖x n‖ ∧
      ‖criticalSigma (x n) (actualNativeEnergy .upper (x n))‖ ≤
        2 * (criticalSigma (x n) (actualNativeEnergy .upper (x n))).im := by
    simpa only [hx] using critical_actual_sigma_sector w hw
  have hLower : ∀ᶠ n in atTop, (x n).im ≤ -‖x n‖ / 2 := by
    simpa only [hx] using critical_actual_lower_half w hw
  obtain ⟨N₁, _, hN₁⟩ := h24 1 (by norm_num)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (hsSmall.and ((hnorm.eventually_ge_atTop (max T (max Tp 100000))).and
      (hσ.and (hLower.and hv))))
  refine ⟨w, x, max N₀ (max N₁ N₂), hx, hw, hnorm, he, ?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₂ : N₂ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  obtain ⟨hs, hlarge, hσn, hln, hvn⟩ := hN₂ n hn₂
  obtain ⟨_, _, _, hsim, _, hxs, _⟩ := hN₁ n hn₁
  have hsδ : ‖actualNativeEnergy .upper (x n)‖ ≤ δ := hs.trans (min_le_left _ _)
  have hsp : ‖actualNativeEnergy .upper (x n)‖ ≤ 1 / 200 := hs.trans (min_le_right _ _)
  have hxT : T ≤ ‖x n‖ := (le_max_left _ _).trans hlarge
  have hxTp : Tp ≤ ‖x n‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hxbig : 100000 ≤ ‖x n‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hsH : actualNativeEnergy .upper (x n) ∈ note9FullDomain :=
    ⟨hsim, by linarith⟩
  have hIm : (x n).im < -40001 := by linarith
  have hsheet := actual_positive_entrance_sheet (hroot n hn₀).2 hsim hvn
  obtain ⟨p, hp0, hj0, hj1, hq, _⟩ := hTriple _ _ hsH hsp hxTp hIm
    (hroot n hn₀).1 (hroot n hn₀).2 hsheet
  obtain ⟨f, hc⟩ := hCritical _ _ hsim.le hsδ hxT hxs.le hln
    hσn.1 hσn.2.1 hσn.2.2 p hp0 hj0 hj1 hq
  refine ⟨p, f, hp0, hj0, hj1, hq, hc, ?_⟩
  have hend := (hc.2.2.2 1 (by norm_num)).2.1
  change actualNativeSolution .upper
    (criticalCurveX (x n) criticalTimeConstant criticalEnergyConstant
      (criticalLogRadius ‖x n‖) f 1) = criticalCoordinate 1 at hend
  rw [hend]
  norm_num [criticalCoordinate, criticalA]
  ring

end WP.Analysis.PainleveCriticalSegment
