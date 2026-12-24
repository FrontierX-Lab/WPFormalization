import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientGradientPeriodization
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.EuclideanGreen
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCoreIntegration

/-! Green's identity in the genuine hyperbolic quotient. The same actual
compact cutoff is used in the quotient integral, in its plane chart
and in the finite local derivative of the deck sum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Filter Topology Metric Function MeasureTheory InnerProductSpace
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FilledWeightCocycle
open scoped UpperHalfPlane MatrixGroups Topology ENNReal BigOperators ComplexConjugate Laplacian ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Exact compact-test Green identity on the original surface. The
second differential expression must be the specified original lift
of the same actual quotient function. -/
theorem quotient_compact_green_of_contDiff_one_two
    (u v w : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (hv : ContDiffOn ℝ 2 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet)
    (hUae : AEStronglyMeasurable u (ActualPDE.surfaceArea Γ))
    (hC : HasCompactSupport u) (hw : AEStronglyMeasurable w (ActualPDE.surfaceArea Γ))
    (hDiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ v z = w (OrbitSurface.projection Γ z)) :
    (∫ x, conj (u x) * w x ∂ActualPDE.surfaceArea Γ) =
      ∫ z in OrbitSurface.fundamentalDomain Γ,
        hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ v) z := by
  classical
  let o := UpperHalfPlane.I
  let π := OrbitSurface.projection Γ
  let D := OrbitSurface.fundamentalDomain Γ
  let U := ActualPDE.zeroExtendedLift Γ u
  let V := ActualPDE.zeroExtendedLift Γ v
  obtain ⟨R,hR⟩ := hC.isBounded.subset_closedBall (π o)
  have hUR (q : ActualPDE.Surface Γ) (hq : u q ≠ 0) : dist q (π o) ≤ R :=
    hR (subset_closure hq)
  obtain ⟨χ,hχ,hχC,hχS,_,hχOne⟩ := exists_quotient_cutoff_partition Γ o R
  obtain ⟨η,hη,hηS,hηOne,_⟩ := exists_upperBall_smooth_cutoff o (R + 2)
  let F (z : ℂ) := (χ z : ℂ) * U z
  let G (z : ℂ) := (η z : ℂ) * V z
  have hUpper (r : ℝ) :
      (fun z : ℍ => (z : ℂ)) '' closedBall o r ⊆ UpperHalfPlane.upperHalfPlaneSet := by
    rintro _ ⟨z,_,rfl⟩
    exact z.im_pos
  have hFs : ContDiff ℝ 1 F :=
    contDiff_cutoff_mul_upper_of_order (hχ.of_le (by simp)) (hχS.trans (hUpper _)) hu
  have hGs : ContDiff ℝ 2 G :=
    contDiff_cutoff_mul_upper_of_order (hη.of_le (by simp)) (hηS.trans (hUpper _)) hv
  have hFsupport : tsupport F ⊆ tsupport χ := by
    apply closure_mono
    intro z hz
    exact fun hχ0 => hz (by simp [F,hχ0])
  have hFc : HasCompactSupport F := hχC.of_isClosed_subset isClosed_closure hFsupport
  have hχBall {z : ℍ} (hz : (z : ℂ) ∈ tsupport χ) : z ∈ closedBall o (R + 1) := by
    obtain ⟨y,hy,he⟩ := hχS hz
    have hye : y = z := UpperHalfPlane.coe_injective he
    exact hye ▸ hy
  have hZero (z : ℂ) (hz : z ∉ tsupport χ) : F =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hz] with y hy
    have h0 : χ y = 0 := notMem_support.mp (fun h => hy (subset_closure h))
    simp [F,h0]
  have hGlocal (z : ℍ) (hz : (z : ℂ) ∈ tsupport χ) : G =ᶠ[𝓝 (z : ℂ)] V := by
    let B := (fun y : ℍ => (y : ℂ)) '' ball o (R + 2)
    have hB : IsOpen B := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
    have hzB : (z : ℂ) ∈ B :=
      ⟨z,(closedBall_subset_ball (by linarith : R + 1 < R + 2) (hχBall hz)),rfl⟩
    filter_upwards [hB.mem_nhds hzB] with y hy
    obtain ⟨p,hp,rfl⟩ := hy
    simp [G,hηOne p (ball_subset_closedBall hp)]
  let P (z : ℂ) : ℂ := conj (F z) * (-(Δ G z))
  let E (z : ℂ) : ℂ := gradientPair (fderiv ℝ F z) (fderiv ℝ G z)
  have hP : Continuous P :=
    (Complex.continuous_conj.comp hFs.continuous).mul (continuous_euclidean_laplacian_of_contDiff_two hGs).neg
  have hFs' := hFs.continuous_fderiv (by simp)
  have hGs' := hGs.continuous_fderiv (by simp)
  have hE : Continuous E := by
    unfold E gradientPair
    exact ((Complex.continuous_conj.comp (hFs'.clm_apply continuous_const)).mul
      (hGs'.clm_apply continuous_const)).add
      ((Complex.continuous_conj.comp (hFs'.clm_apply continuous_const)).mul
        (hGs'.clm_apply continuous_const))
  have hPzero (z : ℂ) (hz : z ∉ tsupport χ) : P z = 0 := by
    simp [P,(hZero z hz).self_of_nhds]
  have hEzero (z : ℂ) (hz : z ∉ tsupport χ) : E z = 0 := by
    have hd : fderiv ℝ F z = 0 := by rw [(hZero z hz).fderiv_eq,fderiv_const_apply]
    simp [E,hd,gradientPair]
  have hOutside (z : ℂ) (hz : z.im ≤ 0) : z ∉ tsupport χ :=
    fun hs => (not_lt_of_ge hz) (hUpper _ (hχS hs))
  let p (z : ℍ) := ((z.im ^ 2 : ℝ) : ℂ) * P (z : ℂ)
  let e (z : ℍ) := ((z.im ^ 2 : ℝ) : ℂ) * E (z : ℂ)
  have hY : Continuous (fun z : ℍ => ((z.im^2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_im.pow 2)
  have hpC : Continuous p := hY.mul (hP.comp UpperHalfPlane.continuous_coe)
  have heC : Continuous e := hY.mul (hE.comp UpperHalfPlane.continuous_coe)
  have hpSupp : support p ⊆ closedBall o (R + 1) := by
    intro z hz
    by_contra hNot
    have hre := hPzero (z : ℂ) (fun h => hNot (hχBall h))
    exact hz (by simp [p,hre])
  have heSupp : support e ⊆ closedBall o (R + 1) := by
    intro z hz
    by_contra hNot
    have hre := hEzero (z : ℂ) (fun h => hNot (hχBall h))
    exact hz (by simp [e,hre])
  have hpI : Integrable p := hpC.integrable_of_hasCompactSupport
    ((isCompact_closedBall o (R+1)).of_isClosed_subset isClosed_closure
      (closure_minimal hpSupp isClosed_closedBall))
  have heI : Integrable e := heC.integrable_of_hasCompactSupport
    ((isCompact_closedBall o (R+1)).of_isClosed_subset isClosed_closure
      (closure_minimal heSupp isClosed_closedBall))
  have hGreen : (∫ z, p z) = ∫ z, e z := by
    calc
      _ = ∫ z, P z := integral_upper_y_sq_cancel P hP.measurable (fun z hz => hPzero z (hOutside z hz))
      _ = ∫ z, E z := euclidean_compact_test_green_contDiff_one_two hFs hGs hFc
      _ = _ := (integral_upper_y_sq_cancel E hE.measurable (fun z hz => hEzero z (hOutside z hz))).symm
  have hpDesc (z : ℍ) : p z = conj (F (z : ℂ)) * w (π z) := by
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have hg := (laplacian_congr_nhds (hGlocal z hz)).eq_of_nhds
      have hwz := hDiff z
      change -((z.im^2 : ℝ) : ℂ) * Δ V (z : ℂ) = w (π z) at hwz
      simp only [p,P,hg,← hwz]
      ring
    · simp [p,hPzero _ hz,(hZero _ hz).self_of_nhds]
  have heDesc (z : ℍ) : e z = hyperbolicGradientPair F V z := by
    by_cases hz : (z : ℂ) ∈ tsupport χ
    · have heq : fderiv ℝ G (z : ℂ) = fderiv ℝ V (z : ℂ) := (hGlocal z hz).fderiv_eq
      simp only [e,E,hyperbolicGradientPair,heq]
    · have heq : fderiv ℝ F (z : ℂ) = 0 := by
        rw [(hZero _ hz).fderiv_eq,fderiv_const_apply]
      simp [e,hEzero _ hz,hyperbolicGradientPair,heq,gradientPair]
  have hpFold (z : ℍ) : (∑' γ : Γ, p (γ • z)) = conj (u (π z)) * w (π z) := by
    simp only [hpDesc,F,U,zeroExtendedLift_coe,π,OrbitSurface.projection_smul,map_mul,Complex.conj_ofReal,mul_assoc]
    have hB (q : ℍ) (hq : χ (q : ℂ) ≠ 0) : dist o q ≤ R + 1 := by
      rw [dist_comm]
      exact hχBall (subset_closure hq)
    obtain ⟨s,hs⟩ := orbitPeriodized_eventually_finite Γ χ hB z
    have hm (γ : Γ) : mobiusComplex (γ : SL(2,ℝ)) (z : ℂ) = ((γ • z : ℍ) : ℂ) := by
      simp only [mobiusComplex,UpperHalfPlane.ofComplex_apply]
      rfl
    by_cases hzero : u (OrbitSurface.projection Γ z) = 0
    · simp [hzero]
    · rw [tsum_eq_sum (s := s)]
      · rw [← Finset.sum_mul,← Complex.ofReal_sum]
        have hSum : ∑ γ ∈ s, χ ((γ • z : ℍ) : ℂ) = 1 := by
          simp_rw [← hm]
          have hTs : (∑' γ : Γ, χ (mobiusComplex (γ : SL(2,ℝ)) (z : ℂ))) =
              ∑ γ ∈ s, χ (mobiusComplex (γ : SL(2,ℝ)) (z : ℂ)) :=
            tsum_eq_sum (fun γ hγ => hs.self_of_nhds γ hγ)
          rw [← hTs]
          exact hχOne z (hUR _ hzero)
        simp [hSum]
      · intro γ hγ
        rw [← hm, hs.self_of_nhds γ hγ]
        simp
  have heFold (z : ℍ) : (∑' γ : Γ, e (γ • z)) = hyperbolicGradientPair U V z := by
    simp_rw [heDesc]
    exact hyperbolicGradientPair_deck_sum_of_contDiff_one Γ u v χ o R hχ hχS hχOne hUR hu (hv.of_le (by decide)) z
  have hπm : Measurable π := OrbitSurface.measurable_projection Γ
  have hMeasure : ActualPDE.surfaceArea Γ = Measure.map π (volume.restrict D) :=
    OrbitSurface.area_eq_map_restrict Γ (OrbitSurface.isFundamentalDomain Γ)
  have hPairMeas : AEStronglyMeasurable (fun x => conj (u x) * w x) (ActualPDE.surfaceArea Γ) :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hUae).mul hw
  calc
    _ = ∫ z in D, conj (u (π z)) * w (π z) := by
      rw [hMeasure] at hPairMeas ⊢
      exact integral_map hπm.aemeasurable hPairMeas
    _ = ∫ z, p z := by simp_rw [← hpFold]; exact integral_deck_sum Γ hpI
    _ = ∫ z, e z := hGreen
    _ = ∫ z in D, hyperbolicGradientPair U V z := by
      simp_rw [← heFold]
      exact (integral_deck_sum Γ heI).symm

theorem quotient_compact_green
    (u v w : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) (hv : ActualPDE.IsSmoothSquareIntegrable Γ v)
    (hC : HasCompactSupport u) (hw : AEStronglyMeasurable w (ActualPDE.surfaceArea Γ))
    (hDiff : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ v z = w (OrbitSurface.projection Γ z)) :
    (∫ x, conj (u x) * w x ∂ActualPDE.surfaceArea Γ) =
      ∫ z in OrbitSurface.fundamentalDomain Γ,
        hyperbolicGradientPair (ActualPDE.zeroExtendedLift Γ u) (ActualPDE.zeroExtendedLift Γ v) z :=
  quotient_compact_green_of_contDiff_one_two Γ u v w (hu.1.of_le (by simp))
    (hv.1.of_le (by simp)) hu.2.aestronglyMeasurable hC hw hDiff

end WP.V5.Task2.CriticalMoving.ActualOperator
