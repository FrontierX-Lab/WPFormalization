import Papers.WP.Proof.Spectral.PattersonSullivan.OrbitPotentialLaplacian
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.QuotientCutoffPartition

/-! A smooth compact forcing on the actual quotient dominates every finite
translated sum of the shifted radial defect. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Metric InnerProductSpace Function
open scoped UpperHalfPlane MatrixGroups Topology Laplacian ContDiff

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Spectral.FilledWeightCocycle

def shiftedPlaneLaplacian (lam : ℝ) (u : ℂ → ℝ) (z : ℍ) : ℝ :=
  -z.im^2 * Δ u (z : ℂ) - lam*u (z : ℂ)

theorem shiftedPlaneLaplacian_centeredKernel (lam s : ℝ) (p z : ℍ) :
    shiftedPlaneLaplacian lam (centeredKernel p s) z =
      (s*(1-s)-lam)*centeredKernel p s z+s*(s+1)*centeredKernel p (s+2) z := by
  have hK := centeredKernel_contDiffAt p s z.im_pos 2
  have hP := positiveLaplacian_centeredKernel p s z.im_pos
  have hComp : Δ (fun w => (centeredKernel p s w : ℂ)) (z : ℂ) =
      (Δ (centeredKernel p s) (z : ℂ) : ℂ) :=
    hK.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  rw [hComp] at hP
  simp only [Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_neg,
    ← Complex.ofReal_add,Complex.ofReal_inj] at hP
  unfold shiftedPlaneLaplacian
  rw [show -z.im^2*Δ (centeredKernel p s) (z : ℂ) = _ from hP]
  ring

private theorem centeredKernel_le_one {s : ℝ} (hs : 0 ≤ s) (p z : ℍ) :
    centeredKernel p s z ≤ 1 := by
  rw [centeredKernel_eq]
  simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one (Real.one_le_cosh (dist p z))
    (neg_nonpos.mpr hs)

private theorem shiftedPlaneLaplacian_centeredKernel_le {lam s : ℝ}
    (hs : 0 ≤ s) (hlam : s*(1-s) < lam) (p z : ℍ) :
    shiftedPlaneLaplacian lam (centeredKernel p s) z ≤ s*(s+1) := by
  rw [shiftedPlaneLaplacian_centeredKernel]
  have hK : 0 ≤ centeredKernel p s z :=
    (coshPoincareKernel_pos s (centerNormalize_mem p z.im_pos)).le
  have hc : 0 ≤ s*(s+1) := by positivity
  have ht := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlam.le) hK
  have hu := mul_le_mul_of_nonneg_left (centeredKernel_le_one (show 0 ≤ s+2 by linarith) p z) hc
  linarith

theorem eventually_shiftedPlaneLaplacian_centeredKernel_nonpos {lam s : ℝ}
    (hs : 0 ≤ s) (hlam : s*(1-s) < lam) :
    ∃ R : ℝ, ∀ p z : ℍ, R < dist p z →
      shiftedPlaneLaplacian lam (centeredKernel p s) z ≤ 0 := by
  let d := lam-s*(1-s)
  let A := s*(s+1)
  have hd : 0 < d := sub_pos.mpr hlam
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let M := max 1 (A/d)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let R := Real.log (2*M)
  refine ⟨R,fun p z hr => ?_⟩
  let T := Real.cosh (dist p z)
  have hT : 0 < T := Real.cosh_pos _
  have hRT : M ≤ T := by
    have hE : 2*M ≤ Real.exp (dist p z) := by
      rw [← Real.exp_log (mul_pos two_pos hM)]
      exact Real.exp_le_exp.mpr hr.le
    dsimp [T]
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-dist p z)]
  have hTT : A ≤ d*T^2 := by
    have hAm : A/d ≤ T := (le_max_right _ _).trans hRT
    have hT₁ : 1 ≤ T := (le_max_left _ _).trans hRT
    calc
      A ≤ d*T := by linarith only [(div_le_iff₀ hd).mp hAm]
      _ ≤ d*T^2 := mul_le_mul_of_nonneg_left (by nlinarith) hd.le
  have hP : centeredKernel p (s+2) z = centeredKernel p s z / T^2 := by
    rw [centeredKernel_eq,centeredKernel_eq]
    change T^(-(s+2)) = T^(-s)/T^2
    rw [show -(s+2) = -s-2 by ring,Real.rpow_sub hT,
      show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  have hB : A/T^2 ≤ d := (div_le_iff₀ (sq_pos_of_pos hT)).mpr hTT
  have hK : 0 ≤ centeredKernel p s z :=
    (coshPoincareKernel_pos s (centerNormalize_mem p z.im_pos)).le
  rw [shiftedPlaneLaplacian_centeredKernel,hP]
  change _ + A*(centeredKernel p s z/T^2) ≤ 0
  rw [show s*(1-s)-lam = -d by dsimp [d]; ring]
  calc
    _ = (-d+A/T^2)*centeredKernel p s z := by ring
    _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hK

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G]

theorem exists_radial_resolvent_forcing {lam s : ℝ} (hs : 0 ≤ s) (hlam : s*(1-s) < lam) :
    ∃ F : OrbitSurface G → ℝ, Continuous F ∧ HasCompactSupport F ∧ (∀ q, 0 ≤ F q) ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (F q : ℂ)))
        ActualPDE.upperHalfPlaneSet ∧
      ∀ (S : Finset G) (z : ℍ),
        (∑ g ∈ S, shiftedPlaneLaplacian lam (centeredKernel (g • UpperHalfPlane.I) s) z)
        ≤ F (OrbitSurface.projection G z) := by
  classical
  obtain ⟨R,hR⟩ := eventually_shiftedPlaneLaplacian_centeredKernel_nonpos hs hlam
  obtain ⟨χ,hχ,hχS,hχ₁,hχ₀⟩ := exists_upperBall_smooth_cutoff UpperHalfPlane.I R
  have hBound (z : ℍ) (hz : χ (z : ℂ) ≠ 0) : dist UpperHalfPlane.I z ≤ R+1 := by
    obtain ⟨w,hw,he⟩ := hχS (subset_closure hz)
    rw [UpperHalfPlane.coe_injective he,mem_closedBall,dist_comm] at hw
    exact hw
  let P (z : ℍ) := orbitPeriodized G χ (z : ℂ)
  let A := s*(s+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let F₀ := OrbitSurface.descend G P (orbitPeriodized_smul G χ)
  let F (q : OrbitSurface G) := A*F₀ q
  have hF (z : ℍ) : F (OrbitSurface.projection G z) = A*P z := rfl
  have hPD (z : ℍ) : ContDiffAt ℝ ∞ (orbitPeriodized G χ) (z : ℂ) :=
    contDiffAt_orbitPeriodized G hχ hBound z
  have hP₀ (z : ℍ) : 0 ≤ P z := tsum_nonneg (fun _ => hχ₀ _)
  have hCont : Continuous F := (OrbitSurface.continuous_iff G F).mpr <|
    continuous_const.mul (continuous_iff_continuousAt.mpr fun z =>
      (hPD z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt)
  have hSupp : support F ⊆ OrbitSurface.projection G '' closedBall UpperHalfPlane.I (R+1) := by
    intro q hq
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective G q
    by_contra h
    apply hq
    rw [hF]
    have hZero (g : G) : χ (mobiusComplex (g : SL(2,ℝ)) (z : ℂ)) = 0 := by
      by_contra hg
      have hMob : mobiusComplex (g : SL(2,ℝ)) (z : ℂ) = ((g • z : ℍ) : ℂ) := by
        rw [mobiusComplex,UpperHalfPlane.ofComplex_apply]
        rfl
      rw [hMob] at hg
      apply h
      refine ⟨g • z, ?_, OrbitSurface.projection_smul G g z⟩
      exact mem_closedBall.mpr ((dist_comm (g • z) UpperHalfPlane.I).trans_le (hBound (g • z) hg))
    simp [P,orbitPeriodized,hZero]
  have hCS := (isCompact_closedBall UpperHalfPlane.I (R+1)).image
    (OrbitSurface.continuous_projection G)
  have hCD : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift G (fun q => (F q : ℂ)))
      ActualPDE.upperHalfPlaneSet := by
    have hC : ContDiffOn ℝ ∞ (fun z => (A*orbitPeriodized G χ z : ℝ))
        ActualPDE.upperHalfPlaneSet :=
      contDiffOn_const.mul (fun z hz => (hPD ⟨z,hz⟩).contDiffWithinAt)
    apply (Complex.ofRealCLM.contDiff.comp_contDiffOn hC).congr
    intro z hz
    rw [ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < z.im from hz)]
    rfl
  refine ⟨F,hCont,hCS.of_isClosed_subset (isClosed_tsupport F) (closure_minimal hSupp hCS.isClosed),
    ?_,hCD,?_⟩
  · intro q
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective G q
    exact mul_nonneg hA (hP₀ z)
  intro S z
  have hTerm (g : G) : shiftedPlaneLaplacian lam (centeredKernel (g • UpperHalfPlane.I) s) z ≤
      A * χ (mobiusComplex ((g⁻¹ : G) : SL(2,ℝ)) (z : ℂ)) := by
    have hDist : dist (g • UpperHalfPlane.I) z = dist UpperHalfPlane.I (g⁻¹ • z) := by
      rw [← (isometry_smul ℍ (g : SL(2,ℝ))).dist_eq UpperHalfPlane.I (g⁻¹ • z)]
      change _ = dist (g • UpperHalfPlane.I) (g • (g⁻¹ • z))
      rw [smul_inv_smul]
    by_cases hIn : dist (g • UpperHalfPlane.I) z ≤ R
    · have ht : χ (mobiusComplex ((g⁻¹ : G) : SL(2,ℝ)) (z : ℂ)) = 1 := by
        rw [mobiusComplex,UpperHalfPlane.ofComplex_apply]
        apply hχ₁ (g⁻¹ • z)
        rw [mem_closedBall,dist_comm,← hDist]
        exact hIn
      rw [ht,mul_one]
      exact shiftedPlaneLaplacian_centeredKernel_le hs hlam _ _
    · exact (hR _ _ (lt_of_not_ge hIn)).trans (mul_nonneg hA (hχ₀ _))
  have hSummable : Summable (fun g : G => χ (mobiusComplex (g : SL(2,ℝ)) (z : ℂ))) := by
    obtain ⟨T,hT⟩ := orbitPeriodized_eventually_finite G χ hBound z
    exact summable_of_hasFiniteSupport (T.finite_toSet.subset
      (fun g hg => by by_contra hn; exact hg (hT.self_of_nhds g hn)))
  rw [hF]
  calc
    _ ≤ ∑ g ∈ S, A * χ (mobiusComplex ((g⁻¹ : G) : SL(2,ℝ)) (z : ℂ)) :=
      Finset.sum_le_sum (fun g _ => hTerm g)
    _ = A * ∑ g ∈ S, χ (mobiusComplex ((g⁻¹ : G) : SL(2,ℝ)) (z : ℂ)) := by
      rw [Finset.mul_sum]
    _ ≤ A * (∑' g : G, χ (mobiusComplex ((g⁻¹ : G) : SL(2,ℝ)) (z : ℂ))) :=
      mul_le_mul_of_nonneg_left ((Equiv.inv G).summable_iff.mpr hSummable
        |>.sum_le_tsum S (fun g _ => hχ₀ _)) hA
    _ = _ := congrArg (A*·)
      ((Equiv.inv G).tsum_eq (fun g : G => χ (mobiusComplex (g : SL(2,ℝ)) (z : ℂ))))

#print axioms shiftedPlaneLaplacian_centeredKernel
#print axioms exists_radial_resolvent_forcing

end WP.V5.Spectral.PattersonSullivan
