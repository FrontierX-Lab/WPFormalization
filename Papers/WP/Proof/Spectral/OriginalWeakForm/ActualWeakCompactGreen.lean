import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalWeakPairFolding
import Papers.WP.Proof.Spectral.OriginalWeakForm.WeakEuclideanGreen
import Papers.WP.Proof.Spectral.OriginalWeakForm.WeightedPlaneBochner
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCoreIntegration

/-! Green's formula on the original complete quotient for an arbitrary
weak first argument and a genuinely compact smooth graph test. -/

noncomputable section
set_option autoImplicit false

open Set Filter Metric MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology Laplacian ENNReal

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

private theorem normalized_castDerivative (q : Plane → ℝ) (hq : Differentiable ℝ q) (z : ℍ) :
    normalizedPlaneDerivative (fun p => (q p : ℂ)) z =
      pair (z.im • (testX q (planeCoordinates z) : ℂ)) (z.im • (testY q (planeCoordinates z) : ℂ)) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp (planeCoordinates z) (hq _).hasFDerivAt).fderiv
  change normalizedPlaneDerivative (Complex.ofRealCLM ∘ q) z = _
  simp only [normalizedPlaneDerivative, normalizedWeakGradient, h, ContinuousLinearMap.comp_apply]
  rfl

private theorem weakGreen_prod_rule_pair (f gx gy G : Plane → ℂ) (q : Plane → ℝ)
    (hq : Differentiable ℝ q) (z : ℍ) :
    z.im ^ 2 •
      (conj (gx (planeCoordinates z) * (q (planeCoordinates z) : ℂ) +
          f (planeCoordinates z) * (testX q (planeCoordinates z) : ℂ)) *
          weakFormDerivative (1, 0) G (planeCoordinates z) +
        conj (gy (planeCoordinates z) * (q (planeCoordinates z) : ℂ) +
          f (planeCoordinates z) * (testY q (planeCoordinates z) : ℂ)) *
          weakFormDerivative (0, 1) G (planeCoordinates z)) =
      (q (planeCoordinates z) : ℂ) * inner ℂ (normalizedWeakGradient gx gy z)
          (normalizedPlaneDerivative G z) +
        conj (f (planeCoordinates z)) * inner ℂ (normalizedPlaneDerivative (fun p => (q p : ℂ)) z)
          (normalizedPlaneDerivative G z) := by
  rw [normalized_castDerivative q hq z]
  simp only [normalizedWeakGradient, normalizedPlaneDerivative, pair_inner,
    Complex.real_smul, map_mul, map_add, Complex.conj_ofReal, Complex.ofReal_pow, weakFormDerivative]
  ring

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 3000000 in
/-- Actual surface Green's formula with a distributional first derivative.
Its hypotheses refer to the same original smooth compact-core expression. -/
theorem quotient_weak_compact_green (u v w : ActualPDE.Surface Γ → ℂ)
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hv : ActualPDE.IsSmoothSquareIntegrable Γ v) (hC : HasCompactSupport v)
    (hw : MemLp w 2 (ActualPDE.surfaceArea Γ))
    (hDiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ v z = w (OrbitSurface.projection Γ z))
    (gx gy : Plane → ℂ) (hWeak : IsWeakGradient Γ u gx gy) :
    (∫ x, conj (u x) * w x ∂ActualPDE.surfaceArea Γ) =
      ∫ z in OrbitSurface.fundamentalDomain Γ,
        inner ℂ (normalizedWeakGradient gx gy z) (normalizedLiftGradient Γ v z) := by
  classical
  let o := UpperHalfPlane.I
  let π := OrbitSurface.projection Γ
  let U := ActualPDE.zeroExtendedLift Γ v
  let F := planeLift Γ u
  obtain ⟨R₀,hR₀⟩ := hC.isBounded.subset_closedBall (π o)
  let R := R₀ + 1
  have hR (z : ℍ) (hz : π z ∈ tsupport v) : dist (π z) (π o) < R := by
    exact (hR₀ hz).trans_lt (lt_add_one R₀)
  obtain ⟨χ,hχ,hχC,hχS,_,hχOne⟩ := exists_quotient_cutoff_partition Γ o R
  obtain ⟨η,hη,hηS,hηOne,_⟩ := exists_upperBall_smooth_cutoff o (R + 2)
  let L := Complex.equivRealProdCLM.symm
  let q := χ ∘ L
  let V := fun z : ℂ => (η z : ℂ) * U z
  let G := V ∘ L
  have hUpper (r : ℝ) : (fun z : ℍ => (z : ℂ)) '' closedBall o r ⊆
      UpperHalfPlane.upperHalfPlaneSet := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  have hVs : ContDiff ℝ (⊤ : ℕ∞) V := contDiff_cutoff_mul_upper hη (hηS.trans (hUpper _)) hv.1
  have hVC : HasCompactSupport V := by
    have hC' : HasCompactSupport η := ((isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe)
      |>.of_isClosed_subset isClosed_closure hηS
    exact (hC'.comp_left Complex.ofReal_zero).mul_right
  have hqS : tsupport q ⊆ upperPlane := by
    change tsupport (χ ∘ L.toHomeomorph) ⊆ upperPlane
    rw [tsupport_comp_eq_preimage χ L.toHomeomorph]
    exact fun p hp => hχS.trans (hUpper _) hp
  have hqC : HasCompactSupport q := hχC.comp_homeomorph L.toHomeomorph
  have hGC : HasCompactSupport G := hVC.comp_homeomorph L.toHomeomorph
  have hGs : ContDiff ℝ (⊤ : ℕ∞) G := hVs.comp L.contDiff
  have hqs : ContDiff ℝ (⊤ : ℕ∞) q := hχ.comp L.contDiff
  have hχBall {z : ℍ} (hz : (z : ℂ) ∈ tsupport χ) : z ∈ closedBall o (R + 1) := by
    obtain ⟨w,hw',hEq⟩ := hχS hz
    have h := UpperHalfPlane.coe_injective hEq
    exact h ▸ hw'
  have hBound (z : ℍ) (hz : χ (z : ℂ) ≠ 0) : dist o z ≤ R + 1 := by
    rw [dist_comm]
    exact hχBall (subset_closure hz)
  have hGlocal (z : ℍ) (hz : (z : ℂ) ∈ tsupport χ) : V =ᶠ[𝓝 (z : ℂ)] U := by
    let B := (fun w : ℍ => (w : ℂ)) '' ball o (R + 2)
    have hB : IsOpen B := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hzB : (z : ℂ) ∈ B := ⟨z,closedBall_subset_ball (by linarith) (hχBall hz),rfl⟩
    filter_upwards [hB.mem_nhds hzB] with y hy
    obtain ⟨p,hp,rfl⟩ := hy
    simp [V,hηOne p (ball_subset_closedBall hp)]
  have hZero (p : Plane) (hp : L p ∉ tsupport χ) : q =ᶠ[𝓝 p] Function.const Plane 0 := by
    have hloc : ∀ᶠ w in 𝓝 (L p), χ w = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp] with w hw'
      exact image_eq_zero_of_notMem_tsupport hw'
    exact (L.continuous.tendsto p).eventually hloc
  have hZero' (p : Plane) (hp : L p ∉ tsupport χ) : q p = 0 ∧ testX q p = 0 ∧ testY q p = 0 := by
    have h := hZero p hp
    have hd : fderiv ℝ q p = fderiv ℝ (Function.const Plane (0 : ℝ)) p := h.fderiv_eq
    rw [fderiv_const] at hd
    exact ⟨h.self_of_nhds,by simp [testX, hd], by simp [testY, hd]⟩
  let P (p : Plane) := conj (F p * (q p : ℂ)) * (-realCoordinateLaplacian G p)
  let Q (p : Plane) := conj (gx p * (q p : ℂ) + F p * (testX q p : ℂ)) *
      weakFormDerivative (1, 0) G p +
    conj (gy p * (q p : ℂ) + F p * (testY q p : ℂ)) * weakFormDerivative (0, 1) G p
  have hO : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hWP := WeakGradientOn.conj (weakGradientOn_smooth_compact_mul hO hWeak q hqs hqC hqS)
  have hCP : ContDiff ℝ (⊤ : ℕ∞) (fun p => -realCoordinateLaplacian G p) :=
    ((contDiff_weakFormDerivative _ (contDiff_weakFormDerivative _ hGs)).add
      (contDiff_weakFormDerivative _ (contDiff_weakFormDerivative _ hGs))).neg
  have hPC : HasCompactSupport (fun p => -realCoordinateLaplacian G p) :=
    (((hGC.fderiv_apply ℝ (1, 0)).fderiv_apply ℝ (1, 0)).add
      ((hGC.fderiv_apply ℝ (0, 1)).fderiv_apply ℝ (0, 1))).neg
  have hPI : Integrable P := complex_test_mul_integrable isOpen_univ _ hCP hPC (subset_univ _) _ hWP.1
  have hQI : Integrable Q := (complex_test_mul_integrable isOpen_univ _
      (contDiff_weakFormDerivative (1, 0) hGs) (hGC.fderiv_apply ℝ (1, 0))
        (subset_univ _) _ hWP.2.1).add
    (complex_test_mul_integrable isOpen_univ _ (contDiff_weakFormDerivative (0, 1) hGs)
      (hGC.fderiv_apply ℝ (0, 1)) (subset_univ _) _ hWP.2.2.1)
  have hVan (p : Plane) (hp : p ∉ upperPlane) : L p ∉ tsupport χ := by
    intro h
    exact hp ((hχS.trans (hUpper _)) h)
  have hP0 (p : Plane) (hp : p ∉ upperPlane) : P p = 0 := by
    simp [P,(hZero' _ (hVan p hp)).1]
  have hQ0 (p : Plane) (hp : p ∉ upperPlane) : Q p = 0 := by
    obtain ⟨hh,hx,hy⟩ := hZero' _ (hVan p hp)
    simp [Q,hh,hx,hy]
  have hLocal : (∫ p, P p) = ∫ p, Q p :=
    weak_euclidean_compact_green hO hWeak q hqs hqC hqS G hGs hGC
  let WP (z : ℍ) := z.im ^ 2 • P (planeCoordinates z)
  let WQ (z : ℍ) := z.im ^ 2 • Q (planeCoordinates z)
  have hTranslated : (∫ z, WP z) = ∫ z, WQ z := by
    rw [integral_weighted_planeCoordinates hPI.aestronglyMeasurable.restrict hP0,
      integral_weighted_planeCoordinates hQI.aestronglyMeasurable.restrict hQ0, hLocal]
  let a (x : ActualPDE.Surface Γ) := conj (u x) * w x
  have hWPeq (z : ℍ) : WP z = (χ (z : ℂ) : ℂ) * a (π z) := by
    have hF : F (planeCoordinates z) = u (π z) := zeroExtendedLift_coe Γ u z
    have hq : q (planeCoordinates z) = χ (z : ℂ) := rfl
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have hLap := (laplacian_congr_nhds (hGlocal z hz)).eq_of_nhds
      have hW := hDiff z
      change -((z.im^2 : ℝ) : ℂ) * Δ U (z : ℂ) = w (π z) at hW
      unfold WP P
      rw [realCoordinateLaplacian_pullback hVs, hF, hq, Function.comp_apply]
      change z.im ^ 2 • (conj (u (π z) * (χ (z : ℂ) : ℂ)) * (-(Δ V (z : ℂ)))) = _
      rw [hLap]
      change _ = (χ (z : ℂ) : ℂ) * (conj (u (π z)) * w (π z))
      rw [← hW]
      simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
      ring
    · have h := (hZero' (planeCoordinates z) hz).1
      simp [WP, P, h, ← hq]
  let NW := normalizedWeakGradient gx gy
  let NV := normalizedLiftGradient Γ v
  have hv₁ : ContDiffOn ℝ 1 U UpperHalfPlane.upperHalfPlaneSet := hv.1.of_le (by simp)
  have hWQeq (z : ℍ) : WQ z = localizedWeakPair Γ u NW NV χ z := by
    have hF : F (planeCoordinates z) = u (π z) := zeroExtendedLift_coe Γ u z
    have hq : q (planeCoordinates z) = χ (z : ℂ) := rfl
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have he : G =ᶠ[𝓝 (planeCoordinates z)] planeLift Γ v :=
        (L.continuous.tendsto (planeCoordinates z)).eventually (hGlocal z hz)
      unfold WQ Q
      rw [weakGreen_prod_rule_pair F gx gy G q (hqs.differentiable (by simp)) z,
        normalizedPlaneDerivative_eq z he, normalizedPlaneDerivative_planeLift Γ v hv₁, hF, hq]
      rfl
    · obtain ⟨h0,hx,hy⟩ := hZero' (planeCoordinates z) hz
      have hc : planeCutoff χ =ᶠ[𝓝 (planeCoordinates z)] fun _ => (0 : ℂ) := by
        filter_upwards [hZero (planeCoordinates z) hz] with p hp
        change (q p : ℂ) = 0
        exact_mod_cast hp
      simp [WQ, Q, h0, hx, hy, localizedWeakPair, ← hq,
        normalizedPlaneDerivative_eq z hc]
  have hWFold (z : ℍ) : (∑' γ : Γ, WP (γ • z)) = a (π z) := by
    simp_rw [hWPeq]
    refine scalar_cutoffPair_deck_sum Γ a χ hχ o z R hBound hχOne ?_
    intro hz
    have hN : π z ∉ tsupport v := fun h => not_lt_of_ge hz (hR z h)
    have hwz := hDiff z
    rw [positiveHyperbolicExpression_eq_zero_of_notMem_tsupport Γ v z hN] at hwz
    simp [a, hwz.symm]
  have hQFold : ∀ᵐ z : ℍ ∂volume, (∑' γ : Γ, WQ (γ • z)) = inner ℂ (NW z) (NV z) := by
    let _ : Countable Γ := countable_of_Lindelof_of_discrete
    have hWae := ae_all_iff.mpr (fun γ : Γ => original_weak_gradient_deck Γ hWeak γ)
    have hVae := ae_all_iff.mpr (fun γ : Γ => original_normalizedLiftGradient_deck Γ v hv₁ γ)
    filter_upwards [hWae,hVae] with z hW hV
    simp_rw [hWQeq]
    refine localizedWeakPair_deck_sum Γ u NW NV χ hχ o z R hBound hχOne hW hV ?_
    exact fun hz => normalizedLiftGradient_eq_zero_of_notMem_tsupport Γ v z (fun h => not_lt_of_ge hz (hR z h))
  have hMap : ActualPDE.surfaceArea Γ = Measure.map π (volume.restrict (OrbitSurface.fundamentalDomain Γ)) :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have ha : AEStronglyMeasurable a (ActualPDE.surfaceArea Γ) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul hw.aestronglyMeasurable
  calc
    _ = ∫ z in OrbitSurface.fundamentalDomain Γ, a (π z) := by
      rw [hMap] at ha ⊢
      exact integral_map (OrbitSurface.measurable_projection Γ).aemeasurable ha
    _ = ∫ z, WP z := by simp_rw [← hWFold]; exact integral_deck_sum Γ (integrable_weighted_planeCoordinates hPI)
    _ = ∫ z, WQ z := hTranslated
    _ = _ := (integral_deck_sum Γ (integrable_weighted_planeCoordinates hQI)).symm.trans
      (integral_congr_ae (ae_restrict_of_ae hQFold))

end WP.V5.Spectral.OriginalWeakForm
