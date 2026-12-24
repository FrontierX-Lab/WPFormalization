import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.EmbeddedBandMassInBall
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreCutoffBounds
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CutoffMassComparison
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy
import Math.Analysis.CompactPositiveMinmax.FiniteGridMassBound
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! A polynomial counting bound for the full actual embedded point measure.
Every finite-energy embedded eigenspan injects into the fixed mesh of a
single logarithmically growing original quotient ball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Spectral.OperatorFormCore PartialSpectral
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CriticalTrials
open WP.Analysis.CompactMinmax

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

local notation "A" => laplacian Γ hG
local notation "μ" => ActualPDE.surfaceArea Γ

private theorem two_dimensional_grid_card_le (x : ℝ) (hx : 0 ≤ x) :
    ((Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(⌈x⌉+1)) (⌈x⌉+1))).card : ℝ) ≤
      (2*x+5)^2 := by
  have hceil := Int.ceil_lt_add_one x
  have hceil0 := Int.ceil_nonneg hx
  let k : ℤ := (⌈x⌉+1)+1-(-(⌈x⌉+1))
  have hk : 0 ≤ k := by dsimp only [k]; omega
  have hK : (((k.toNat : ℕ) : ℤ) : ℝ) = 2 * (⌈x⌉ : ℝ) + 3 := by
    rw [Int.toNat_of_nonneg hk]
    push_cast [k]
    ring
  rw [Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Int.card_Icc]
  change (↑(k.toNat^2) : ℝ) ≤ _
  rw [Nat.cast_pow,← Int.cast_natCast,hK]
  apply pow_le_pow_left₀ (by positivity : 0 ≤ 2*(⌈x⌉ : ℝ)+3) _ 2
  linarith only [hceil]

set_option maxHeartbeats 3000000 in
/-- The literal embedded point spectral measure, including its full
multiplicities at and above one quarter, grows polynomially. -/
theorem exists_actual_embedded_point_mass_polynomial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1/4 ≤ R →
      pointSpectralMeasure A (Icc (1/4 : ℝ) R) ≤ ENNReal.ofReal (C * (R+1)^12) := by
  obtain ⟨D,M,hD,hM,hMass⟩ := exists_embeddedBand_log_ball_mass_lower Γ hG
  obtain ⟨A₀,hA₀,hCut⟩ := exists_surface_smooth_cutoff_exponential_energy Γ
  let G := Real.exp (D+1)*M
  let L := 16*(Real.sqrt A₀+1)*G^5
  have hG₀ : 0 < G := mul_pos (Real.exp_pos _) (zero_lt_one.trans_le hM)
  have hL : 0 ≤ L := by positivity
  refine ⟨(2*L+5)^2,by positivity,fun R hR => ?_⟩
  let r := D+Real.log (M*(R+1))
  let t := Real.exp (r+1)
  have hR₁ : 1 ≤ R+1 := by linarith only [hR]
  have hY₁ : 1 ≤ M*(R+1) := one_le_mul_of_one_le_of_one_le hM hR₁
  have hr : 0 ≤ r := add_nonneg hD (Real.log_nonneg hY₁)
  have ht : 0 < t := Real.exp_pos _
  have ht₁ : 1 ≤ t := Real.one_le_exp_iff.mpr (by positivity)
  have htG : t = G*(R+1) := by
    dsimp only [t,r,G]
    rw [show D+Real.log (M*(R+1))+1 = (D+1)+Real.log (M*(R+1)) by ring,
      Real.exp_add,Real.exp_log (zero_lt_one.trans_le hY₁)]
    ring
  let Λ := Real.sqrt A₀*t^3*(R+1)
  have hΛ : 0 ≤ Λ := by positivity
  let a := 1/(2*t)
  let η := 1/(16*t*(Λ+1))
  have ha : 0 < a := by positivity
  have hη : 0 < η := by positivity
  have hGap : 16*Λ^2*η^2 < a^2 := by
    have hSmall : Λ/(Λ+1) ≤ 1 :=
      (div_le_one (by positivity : 0 < Λ+1)).mpr (le_add_of_nonneg_right zero_le_one)
    have hEq : 16*Λ^2*η^2 = (a^2/4)*(Λ/(Λ+1))^2 := by
      dsimp only [a,η]
      field_simp [ht.ne',show Λ+1 ≠ 0 by positivity]
      ring
    rw [hEq]
    have hSq := pow_le_pow_left₀ (by positivity : 0 ≤ Λ/(Λ+1)) hSmall 2
    calc
      _ ≤ a^2/4 := by
        exact mul_le_of_le_one_right (by positivity) (by simpa only [one_pow] using hSq)
      _ < _ := by nlinarith only [sq_pos_of_pos ha]
  obtain ⟨χ,hχ,hχS,hχOne,hχEnergy⟩ := hCut r hr
  let W := embeddedBandSpace Γ hG R
  let S := embeddedBandEnergies Γ hG R
  let : FiniteDimensional ℂ W := finiteDimensional_embeddedBandSpace Γ hG R hR
  let f := actualEigenspanRepresentative Γ hG S
  let P : W →ₗ[ℂ] (ℂ → ℂ) :=
    { toFun := fun p z => (χ z : ℂ)*ActualPDE.zeroExtendedLift Γ (f p) z
      map_add' := by
        intro p q
        funext z
        simp only [map_add,zeroExtendedLift_add Γ,Pi.add_apply,mul_add]
      map_smul' := by
        intro c p
        funext z
        simp only [map_smul,zeroExtendedLift_smul Γ,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
        ring }
  have hP (p : W) : ContDiff ℝ ∞ (P p) ∧ tsupport (P p) ⊆ closedBall 0 t ∧
      (∫ z, ‖fderiv ℝ (P p) z‖^2) ≤ (Λ*‖p‖)^2 ∧
      a^2*‖p‖^2 ≤ ∫ z, ‖P p z‖^2 := by
    obtain ⟨v,hf,hv,hfP,hvP,hΔ⟩ := actualEigenspanRepresentative_spec Γ hG S p
    let e := complexSurfaceGradientDensity Γ (f p) (hf.1.of_le (by simp))
    have he := actual_smooth_graph_gradient_energy_le Γ (f p) v hf hv hΔ
    change Integrable e μ ∧ (∫ q,e q ∂μ) ≤ (inner ℂ (hf.2.toLp (f p)) (hv.toLp v)).re at he
    rw [hfP,hvP] at he
    have hEC : Continuous e :=
      continuous_complexSurfaceGradientDensity Γ (f p) (hf.1.of_le (by simp))
    have hEF (z : ℍ) : e (OrbitSurface.projection Γ z) =
        z.im^2*(‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ (f p)) (z : ℂ) 1‖^2 +
          ‖fderiv ℝ (ActualPDE.zeroExtendedLift Γ (f p)) (z : ℂ) Complex.I‖^2) :=
      complexSurfaceGradientDensity_projection Γ (f p) (hf.1.of_le (by simp)) z
    have hEP (q : ActualPDE.Surface Γ) : 0 ≤ e q := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
      rw [hEF]
      positivity
    have hRmul : R+1 ≤ (R+1)^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hR₁ (zero_le_one.trans hR₁)]
    have hOne : (1 : ℝ) ≤ (R+1)^2 := hR₁.trans hRmul
    let C := (R+1)*‖p‖
    have hPC : ‖hf.2.toLp (f p)‖^2 ≤ C^2 := by
      rw [hfP,mul_pow]
      change ‖p‖^2 ≤ (R+1)^2*‖p‖^2
      nth_rw 1 [← one_mul (‖p‖^2)]
      exact mul_le_mul_of_nonneg_right hOne (sq_nonneg _)
    have heC : (∫ q,e q ∂μ) ≤ C^2 := by
      refine he.2.trans ((embeddedBandSpace_graph_energy_le Γ hG R p).trans ?_)
      change (R+1)*‖p‖^2 ≤ C^2
      rw [show C^2 = (R+1)^2*‖p‖^2 by dsimp [C]; ring]
      exact mul_le_mul_of_nonneg_right hRmul (sq_nonneg _)
    obtain ⟨hPS,hPT,hPE⟩ := hχEnergy (f p) hf C hPC e hEC he.1 hEP hEF heC
    have hΛEq : A₀ * Real.exp (6*(r+1))*C^2 = (Λ*‖p‖)^2 := by
      have ht6 : Real.exp (6*(r+1)) = t^6 := by
        dsimp only [t]
        rw [← Real.exp_nat_mul]
        norm_num
      rw [ht6]
      dsimp only [Λ,C]
      rw [show (Real.sqrt A₀*t^3*(R+1)*‖p‖)^2 =
        (Real.sqrt A₀)^2*(t^6*((R+1)*‖p‖)^2) by ring,Real.sq_sqrt hA₀.le]
      ring
    refine ⟨hPS,hPT,hPE.trans_eq hΛEq,?_⟩
    have hPSup : HasCompactSupport (P p) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hPT
    have hPLp : MemLp (P p) 2 volume := hPS.continuous.memLp_of_hasCompactSupport hPSup
    have hCont := actual_complex_surface_continuous Γ (f p) (hf.1.of_le (by simp))
    have hQ := quotient_ball_restricted_mass_le_exp_cutoff Γ r χ hχOne (f p) hCont hf.2
      hPS.continuous hPLp
    change _ ≤ Real.exp r * ‖hPLp.toLp (P p)‖ at hQ
    rw [hfP] at hQ
    have hQSq := pow_le_pow_left₀ (norm_nonneg _) hQ 2
    rw [mul_pow,complexLp_norm_sq_eq_integral hPLp] at hQSq
    have hLower := (hMass R hR p).trans hQSq
    have htR : Real.exp r ≤ t := Real.exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one)
    have hInt : 0 ≤ ∫ z, ‖P p z‖^2 := integral_nonneg fun _ => sq_nonneg _
    have htSq := pow_le_pow_left₀ (Real.exp_pos r).le htR 2
    have hAbs := hLower.trans (mul_le_mul_of_nonneg_right htSq hInt)
    change (1/2 : ℝ)*‖p‖^2 ≤ t^2 * ∫ z, ‖P p z‖^2 at hAbs
    have haEq : a^2*t^2 = 1/4 := by
      dsimp [a]
      field_simp [ht.ne']
      norm_num
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    rw [mul_right_comm,haEq]
    nlinarith only [hAbs,sq_nonneg ‖p‖]
  let E := EuclideanSpace ℝ (Fin 2)
  let J : E ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hJ : MeasurePreserving (J : E → ℂ) := J.measurePreserving
  let F : W →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun p => P p ∘ J
      map_add' := by intro p q; funext z; simp [Function.comp_def]
      map_smul' := by intro c p; funext z; simp [Function.comp_def] }
  have hFS (p : W) : ContDiff ℝ 1 (F p) := ((hP p).1.comp J.contDiff).of_le (by simp)
  have hFT (p : W) : tsupport (F p) ⊆ closedBall 0 t := by
    change tsupport (P p ∘ J.toHomeomorph) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro z hz
    have h := (hP p).2.1 hz
    rw [mem_closedBall,dist_zero_right] at h ⊢
    simpa only [LinearIsometryEquiv.coe_toHomeomorph,J.norm_map] using h
  have hFmass (p : W) : a^2*‖p‖^2 ≤ ∫ z, ‖F p z‖^2 := by
    have he := hJ.integral_comp J.toHomeomorph.toMeasurableEquiv.measurableEmbedding (fun z => ‖P p z‖^2)
    exact (hP p).2.2.2.trans_eq he.symm
  have hFenergy (p : W) : (∫ z, ‖fderiv ℝ (F p) z‖^2) ≤ (Λ*‖p‖)^2 := by
    have hPc := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hP p).2.1
    have hFc := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hFT p)
    have hpI : Integrable (fun z : ℂ => ‖fderiv ℝ (P p) z‖^2) volume :=
      integrable_sq_norm_fderiv
        ((hP p).1.of_le (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)) hPc
    have hfI : Integrable (fun z : E => ‖fderiv ℝ (F p) z‖^2) volume :=
      integrable_sq_norm_fderiv (hFS p) hFc
    have hJI := hJ.integrable_comp_of_integrable hpI
    have hInt := hJ.integral_comp J.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      (fun z => ‖fderiv ℝ (P p) z‖^2)
    refine (integral_mono hfI hJI (fun z => ?_)).trans (hInt.trans_le (hP p).2.2.1)
    let L' := J.toContinuousLinearEquiv
    change ‖fderiv ℝ (P p ∘ L') z‖^2 ≤ ‖fderiv ℝ (P p) (J z)‖^2
    have hPd : DifferentiableAt ℝ (P p) (L' z) := (hP p).1.differentiable (by simp) _
    rw [fderiv_comp z hPd L'.differentiableAt,L'.fderiv]
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    exact ((fderiv ℝ (P p) (J z)).opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) J.toLinearIsometry.norm_toContinuousLinearMap_le)
  have hDim := finrank_le_cube_card_of_complex_smooth_energy F t η Λ a hη hΛ hGap
    hFS hFT hFenergy hFmass
  have hDen : t/η = 16*t^2*(Λ+1) := by dsimp only [η]; field_simp
  have ht₃ : 1 ≤ t^3 := one_le_pow₀ ht₁
  have hΛ₁ : Λ+1 ≤ (Real.sqrt A₀+1)*t^3*(R+1) := by
    have h := one_le_mul_of_one_le_of_one_le ht₃ hR₁
    dsimp only [Λ]
    nlinarith only [h]
  have hGridX : t/η ≤ L*(R+1)^6 := by
    rw [hDen]
    calc
      _ ≤ 16*t^2*((Real.sqrt A₀+1)*t^3*(R+1)) :=
        mul_le_mul_of_nonneg_left hΛ₁ (by positivity)
      _ = _ := by rw [htG]; dsimp only [L]; ring
  have hGrid : (2*(t/η)+5)^2 ≤ (2*L+5)^2*(R+1)^12 := by
    have hR₆ : 1 ≤ (R+1)^6 := one_le_pow₀ hR₁
    have h₁ : 2*(t/η)+5 ≤ (2*L+5)*(R+1)^6 := by linarith only [hGridX,hR₆]
    rw [show (2*L+5)^2*(R+1)^12 = ((2*L+5)*(R+1)^6)^2 by ring]
    exact pow_le_pow_left₀ (by positivity) h₁ 2
  have hDimR : (Module.finrank ℂ W : ℝ) ≤ (2*L+5)^2*(R+1)^12 :=
    (Nat.cast_le.mpr hDim).trans ((two_dimensional_grid_card_le _ (by positivity)).trans hGrid)
  rw [actual_embedded_point_measure_eq_finrank Γ hG R hR]
  simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hDimR

end WP.V5.Task2.CriticalMoving.ActualOperator
