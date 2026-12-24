import Papers.WP.Proof.Spectral.OriginalWeakForm.FundamentalDomainCauchy
import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualNormalizedGradient
import Papers.WP.Proof.Spectral.OperatorFormCore.ActualApplication
import Papers.WP.Proof.Spectral.OperatorFormCore.Classical
import Papers.WP.Proof.Spectral.ActualFormAlgebra.Triangle

/-! A finite original dual form determines one compact-smooth sequence
whose normalized gradients have the actual L² limit on the fundamental domain
and a pointwise almost-everywhere limit throughout the upper half-plane. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.CriticalTrials WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Spectral.ActualFormAlgebra

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

local notation "FD" => volume.restrict (OrbitSurface.fundamentalDomain Γ)

/-- A witness on the original quotient with its actual normalized gradient
limit and the exact energy. The witness is built from the core theorem. -/
structure ActualFormGradientLimit (u : ActualPDE.L2Space Γ) where
  smooth : ℕ → ActualPDE.Surface Γ → ℂ
  smoothness : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (smooth n)
  compact : ∀ n, HasCompactSupport (smooth n)
  tendstoMass : Tendsto (fun n => (smoothness n).2.toLp (smooth n)) atTop (𝓝 u)
  gradient : ℍ → GradientPair
  pointwise : ∀ᵐ z : ℍ ∂volume,
    Tendsto (fun n => normalizedLiftGradient Γ (smooth n) z) atTop (𝓝 (gradient z))
  gradientFD : MemLp gradient 2 FD
  smoothGradientFD : ∀ n, MemLp (normalizedLiftGradient Γ (smooth n)) 2 FD
  tendstoGradientFD : Tendsto
    (fun n => (smoothGradientFD n).toLp (normalizedLiftGradient Γ (smooth n)))
    atTop (𝓝 (gradientFD.toLp gradient))
  energyEq : ‖gradientFD.toLp gradient‖ ^ 2 = (energy Γ hG u).toReal
  gradientDifference : Tendsto
    (fun ij : ℕ × ℕ => energy Γ hG ((smoothness ij.1).2.toLp (smooth ij.1) -
      (smoothness ij.2).2.toLp (smooth ij.2))) (atTop ×ˢ atTop) (𝓝 0)

private theorem positiveHyperbolicExpression_sub (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v)
    (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ (u - v) z =
      ActualPDE.positiveHyperbolicExpression Γ u z - ActualPDE.positiveHyperbolicExpression Γ v z := by
  calc
    _ = ActualPDE.positiveHyperbolicExpression Γ (u + (-1 : ℂ) • v) z := by
      simp [sub_eq_add_neg]
    _ = ActualPDE.positiveHyperbolicExpression Γ u z +
        ActualPDE.positiveHyperbolicExpression Γ ((-1 : ℂ) • v) z :=
      positiveHyperbolicExpression_add Γ u ((-1 : ℂ) • v) hu
        (smoothSquareIntegrable_smul Γ (-1) v hv) z
    _ = _ := by rw [positiveHyperbolicExpression_smul Γ (-1) v hv z, neg_one_smul, sub_eq_add_neg]

set_option maxHeartbeats 2500000 in
-- This is the original compact core, where the source witnesses carry dependent `MemLp` proofs.
/-- Every vector of finite original dual energy has a pointwise gradient
limit from a single original compact-smooth sequence. -/
theorem exists_actualFormGradientLimit (u : ActualPDE.L2Space Γ) (hu : energy Γ hG u < ∞) :
    Nonempty (ActualFormGradientLimit Γ hG u) := by
  obtain ⟨p, hpMass, hpErr, hpQ⟩ :=
    OperatorFormCore.actual_graph_approximation_of_formCoreTarget
      OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core Γ hG u hu
  have hRaw (n : ℕ) := (compactCoreGraph_mem_iff Γ (p n).val).mp (p n).property
  choose F V hF hV hC hDeriv hFP hVP using hRaw
  have h₁ (n : ℕ) : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (F n))
      UpperHalfPlane.upperHalfPlaneSet := (hF n).1.of_le (by simp)
  have hInner (n : ℕ) := normalizedLiftGradient_core_energy Γ hG (p n)
    (hF n) (hV n) (hC n) (hDeriv n) (hFP n) (hVP n)
  choose hL hNorm using hInner
  let w (n : ℕ) := (hL n).toLp (normalizedLiftGradient Γ (F n))
  have hMass : Tendsto (fun n => (hF n).2.toLp (F n)) atTop (𝓝 u) := by
    simpa only [hFP] using hpMass
  have hDifference := actual_energy_difference_tendsto_zero Γ hG (fun n => (p n).val.1) u hpErr
  have hDist (i j : ℕ) : ‖w i - w j‖ ^ 2 = (energy Γ hG ((p i).val.1 - (p j).val.1)).toReal := by
    let A := F i - F j
    let B := V i - V j
    have hA : ActualPDE.IsSmoothSquareIntegrable Γ A := by
      simpa only [A, sub_eq_add_neg, neg_one_smul] using smoothSquareIntegrable_add Γ (F i)
        ((-1 : ℂ) • F j) (hF i) (smoothSquareIntegrable_smul Γ (-1) (F j) (hF j))
    have hB : MemLp B 2 (ActualPDE.surfaceArea Γ) := (hV i).sub (hV j)
    have hAB (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ A z = B (OrbitSurface.projection Γ z) := by
      change ActualPDE.positiveHyperbolicExpression Γ (F i - F j) z = _
      rw [positiveHyperbolicExpression_sub Γ (F i) (F j) (hF i) (hF j), hDeriv i, hDeriv j]
      rfl
    have hAP : hA.2.toLp A = (p i - p j : compactCoreGraph Γ).val.1 := by
      change ((hF i).2.sub (hF j).2).toLp (F i - F j) = (p i).val.1 - (p j).val.1
      rw [MemLp.toLp_sub (hF i).2 (hF j).2, hFP, hFP]
    have hBP : hB.toLp B = (p i - p j : compactCoreGraph Γ).val.2 := by
      change ((hV i).sub (hV j)).toLp (V i - V j) = (p i).val.2 - (p j).val.2
      rw [MemLp.toLp_sub (hV i) (hV j), hVP, hVP]
    obtain ⟨hA', hRaw⟩ := normalizedLiftGradient_core_energy Γ hG (p i - p j)
      hA hB ((hC i).sub (hC j)) hAB hAP hBP
    have he : w i - w j = hA'.toLp (normalizedLiftGradient Γ A) := by
      dsimp only [w]
      rw [← (hL i).toLp_sub (hL j)]
      apply MemLp.toLp_congr
      exact Eventually.of_forall fun z => (normalizedLiftGradient_sub Γ (F i) (F j) (h₁ i) (h₁ j) z).symm
    rw [he, hRaw]
    rfl
  have hWC : CauchySeq w := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hDifference).eventually
      (gt_mem_nhds (sq_pos_of_pos hε))
    change (∀ᶠ a : ℕ × ℕ in atTop ×ˢ atTop,
      (energy Γ hG ((p a.1).val.1 - (p a.2).val.1)).toReal < ε ^ 2) at ht
    rw [prod_atTop_atTop_eq] at ht
    obtain ⟨N, hN⟩ := Filter.eventually_atTop_prod_self'.mp ht
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, hDist]
    exact hN i hi j hj
  obtain ⟨g, k, hk, hAE⟩ := exists_strictMono_ae_tendsto_of_cauchyLp
    (fun n => normalizedLiftGradient Γ (F n)) hL hWC
  have hAll : ∀ᵐ z : ℍ ∂volume,
      CauchySeq (fun n => normalizedLiftGradient Γ (F (k n)) z) := by
    let _ : Countable Γ := countable_of_Lindelof_of_discrete
    exact ae_cauchySeq_of_fundamentalDomain (OrbitSurface.isFundamentalDomain Γ)
      (OrbitSurface.measurable_fundamentalDomain Γ) (fun n => normalizedLiftGradient Γ (F (k n)))
      (fun γ z m n => normalizedLiftGradient_dist_deck Γ _ _ (h₁ (k m)) (h₁ (k n)) γ z)
      (hAE.mono fun _ h => h.cauchySeq)
  classical
  let t (z : ℍ) := if h : CauchySeq (fun n => normalizedLiftGradient Γ (F (k n)) z) then
      (cauchySeq_tendsto_of_complete h).choose else 0
  have hT : ∀ᵐ z : ℍ ∂volume,
      Tendsto (fun n => normalizedLiftGradient Γ (F (k n)) z) atTop (𝓝 (t z)) := by
    filter_upwards [hAll] with z hz
    simpa only [t, dite_eq_left hz] using (cauchySeq_tendsto_of_complete hz).choose_spec
  have hEg : t =ᵐ[FD] g := by
    filter_upwards [ae_restrict_of_ae hT, hAE] with z hz hgz
    exact tendsto_nhds_unique hz hgz
  have hMem : MemLp t 2 FD := (Lp.memLp g).ae_eq hEg.symm
  have hTg : hMem.toLp t = g := Lp.ext (hMem.coeFn_toLp.trans hEg)
  obtain ⟨g', hg'⟩ := cauchySeq_tendsto_of_complete hWC
  have hgg' : g' = g := by
    obtain ⟨r, hr, hrAE⟩ := (tendstoInMeasure_of_tendsto_Lp (hg'.comp hk.tendsto_atTop)).exists_seq_tendsto_ae
    have hRep : ∀ᵐ z ∂FD, ∀ n : ℕ, w n z = normalizedLiftGradient Γ (F n) z :=
      ae_all_iff.mpr fun n => (hL n).coeFn_toLp
    apply Lp.ext
    filter_upwards [hAE, hrAE, hRep] with z ha hb hRep'
    have hFun : (fun n => w (k (r n)) z) = (fun n => normalizedLiftGradient Γ (F (k (r n))) z) :=
      funext fun n => hRep' (k (r n))
    change Tendsto (fun n => w (k (r n)) z) atTop (𝓝 (g' z)) at hb
    rw [hFun] at hb
    exact tendsto_nhds_unique hb (ha.comp hr.tendsto_atTop)
  have hQlim := (ENNReal.tendsto_toReal hu.ne).comp hpQ
  have hNormLim := ((continuous_norm.pow 2).tendsto g').comp hg'
  have hEnergy : ‖hMem.toLp t‖ ^ 2 = (energy Γ hG u).toReal := by
    rw [hTg, ← hgg']
    exact tendsto_nhds_unique hNormLim (hQlim.congr (fun n => (hNorm n).symm))
  have hDifference' := hDifference.comp (hk.tendsto_atTop.prodMap hk.tendsto_atTop)
  refine ⟨⟨F ∘ k, fun n => hF (k n), fun n => hC (k n), hMass.comp hk.tendsto_atTop,
    t, hT, hMem, fun n => hL (k n), ?_, hEnergy, ?_⟩⟩
  · rw [hTg, ← hgg']
    exact hg'.comp hk.tendsto_atTop
  · change Tendsto (fun ij : ℕ × ℕ => energy Γ hG ((p (k ij.1)).val.1 - (p (k ij.2)).val.1))
      (atTop ×ˢ atTop) (𝓝 0) at hDifference'
    simpa only [Function.comp_apply, hFP] using hDifference'

end WP.V5.Spectral.OriginalWeakForm
