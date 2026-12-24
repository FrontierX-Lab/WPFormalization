import Papers.WP.Proof.Spectral.EisensteinConstantTerm.IncomingCuspWave
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent

/-! The exact defect of the cutoff incoming wave is supported in the compact
transition band on the actual quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.MarkedQuotientTransport

variable (Γ : Subgroup SL(2,ℝ)) (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem cuspCosetHeight_continuous (q : CuspCosets Γ C j) :
    Continuous (cuspCosetHeight Γ C j q) :=
  UpperHalfPlane.continuous_im.comp ((isometry_smul ℍ (C.scaling j)⁻¹).continuous.comp
    (isometry_smul ℍ ((q.out : Γ) : SL(2,ℝ))).continuous)

/-- The compact image of the actual normalized width-one height band. -/
def originalCuspTransitionBand (T : ℝ) : Set (ActualPDE.Surface Γ) :=
  cuspBandMap Γ C j '' (Icc (0:ℝ) 1 ×ˢ Icc T (T+1))

private theorem projection_mem_transitionBand_of_height (T : ℝ) (hT : C.height j < T) (z : ℍ)
    (q : CuspCosets Γ C j) (hq : cuspCosetHeight Γ C j q z ∈ Icc T (T+1)) :
    OrbitSurface.projection Γ z ∈ originalCuspTransitionBand Γ C j T := by
  let w : ℍ := (C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z
  let y : {y : ℝ // 0 < y} := ⟨w.im,w.im_pos⟩
  have hY : w.im ∈ Icc T (T+1) := hq
  refine ⟨(Int.fract w.re,w.im),⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,hY⟩,?_⟩
  have hZ : Cusps.upperPoint w.re y = w := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simp [Cusps.upperPoint,y,UpperHalfPlane.coe_re]
    · simp [Cusps.upperPoint,y,UpperHalfPlane.coe_im]
  have hD : C.height j ≤ w.im := hT.le.trans hY.1
  have hF := original_cusp_generator_zpow_moves_period Γ C j ⌊w.re⌋ (Int.fract w.re) y
  rw [Int.fract_add_floor,hZ] at hF
  have h' : (C.generator j)^⌊w.re⌋ • (C.scaling j • Cusps.upperPoint (Int.fract w.re) y) = q.out • z := by
    change ((C.generator j : SL(2,ℝ))^⌊w.re⌋) •
      (C.scaling j • Cusps.upperPoint (Int.fract w.re) y) = ((q.out : Γ) : SL(2,ℝ)) • z
    simpa only [w,smul_inv_smul] using hF
  have hp := congrArg (OrbitSurface.projection Γ) h'
  simp only [OrbitSurface.projection_smul] at hp
  simpa only [cuspBandMap,Cusps.horocyclePoint,max_eq_right hD] using hp

variable [IsCancelSMul Γ ℍ]

private theorem cutoff_lift_germ (s : ℂ) {T : ℝ} (hT : C.height j < T) (z : ℍ) :
    let f := ActualPDE.zeroExtendedLift Γ (originalIncomingCuspWave Γ C j s T)
    (f =ᶠ[𝓝 (z : ℂ)] (fun _ : ℂ => 0)) ∨
    ∃ q : CuspCosets Γ C j, C.height j < cuspCosetHeight Γ C j q z ∧
      ∀ᶠ w : ℍ in 𝓝 z, f (w : ℂ) = incomingCuspRadialProfile s T (cuspCosetHeight Γ C j q w) := by
  let f := ActualPDE.zeroExtendedLift Γ (originalIncomingCuspWave Γ C j s T)
  have hF (w : ℍ) : f (w : ℂ) = cuspProfileUpstairs Γ C j (incomingCuspRadialProfile s T) w := by
    simp only [f,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < (w : ℂ).im from w.im_pos),
      originalIncomingCuspWave,cuspProfile_projection]
  rcases cuspProfileUpstairs_eventually_zero_or_single Γ C j (incomingCuspRadialProfile s T) hT
      (fun _ => incomingCuspRadialProfile_zero s) z with h0|⟨q,hq,hqLocal⟩
  · left
    rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.EventuallyEq,Filter.eventually_map]
    exact h0.mono fun w hw => (hF w).trans hw
  · exact Or.inr ⟨q,hq,hqLocal.mono fun w hw => (hF w).trans hw⟩

variable [DiscreteTopology Γ]

/-- Compact forcing for the original incoming wave at every regular parameter, with the exact original positive Laplace convention. -/
theorem exists_original_incoming_cusp_compact_force_regular (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) {T : ℝ} (hT : C.height j < T) :
    ∃ F : ActualPDE.Surface Γ → ℂ, Continuous F ∧ MemLp F 2 (ActualPDE.surfaceArea Γ) ∧
      tsupport F ⊆ originalCuspTransitionBand Γ C j T ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (originalIncomingCuspWave Γ C j s T) z -
        s*(1-s)*originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) =
          F (OrbitSurface.projection Γ z) := by
  let u := originalIncomingCuspWave Γ C j s T
  let f := ActualPDE.zeroExtendedLift Γ u
  let eigenvalue := s*(1-s)
  have hu := original_incoming_cusp_wave_smooth Γ C j s hT
  let d : ActualPDE.Surface Γ → ℂ := Quotient.lift (ActualPDE.positiveHyperbolicExpression Γ u) (by
    intro z w hz
    obtain ⟨a,ha⟩ := (OrbitSurface.projection_eq_iff Γ z w).mp (Quotient.sound hz)
    exact (ha ▸ actual_positive_expression_invariant Γ u hu a z).symm)
  have hD : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = d (OrbitSurface.projection Γ z) :=
    fun _ => rfl
  have hd : Continuous d := by
    apply (OrbitSurface.continuous_iff Γ d).mpr
    convert actual_positive_expression_continuous Γ u hu using 1
    funext z
    exact (hD z).symm
  let F (w : ActualPDE.Surface Γ) := d w - eigenvalue*u w
  have hF : Continuous F := hd.sub (continuous_const.mul
    (continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn))
  have hEval (z : ℍ) : F (OrbitSurface.projection Γ z) =
      -(((z.im^2 : ℝ) : ℂ)) * Laplacian.laplacian f (z : ℂ) - eigenvalue*f (z : ℂ) := by
    change d (OrbitSurface.projection Γ z) - eigenvalue*u (OrbitSurface.projection Γ z) = _
    rw [←hD]
    simp only [f,ActualPDE.positiveHyperbolicExpression,ActualPDE.zeroExtendedLift,
      dite_eq_left (show 0 < (z : ℂ).im from z.im_pos)]
  have hCompact : IsCompact (originalCuspTransitionBand Γ C j T) :=
    (isCompact_Icc.prod isCompact_Icc).image (cuspBandMap_continuous Γ C j)
  have hSupp : Function.support F ⊆ originalCuspTransitionBand Γ C j T := by
    intro x hx
    by_contra hOutside
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ x
    have hAway (q : CuspCosets Γ C j) : cuspCosetHeight Γ C j q z < T ∨ T+1 < cuspCosetHeight Γ C j q z := by
      by_contra! hq
      exact hOutside (projection_mem_transitionBand_of_height Γ C j T hT z q hq)
    have hZero (hE : f =ᶠ[𝓝 (z : ℂ)] (fun _ : ℂ => 0)) : F (OrbitSurface.projection Γ z) = 0 := by
      rw [hEval,(laplacian_congr_nhds hE).eq_of_nhds,hE.eq_of_nhds,laplacian_const]
      simp
    rcases cutoff_lift_germ Γ C j s hT z with hE|⟨q,_,hqLocal⟩
    · exact hx (hZero hE)
    · rcases hAway q with hLow|hHigh
      · apply hx
        apply hZero
        rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.EventuallyEq,Filter.eventually_map]
        have hNear := (cuspCosetHeight_continuous Γ C j q).continuousAt.eventually_lt continuousAt_const hLow
        filter_upwards [hqLocal,hNear] with w hw hwLow
        exact hw.trans (incomingCuspRadialProfile_zero s hwLow.le)
      · have hNear := continuousAt_const.eventually_lt (cuspCosetHeight_continuous Γ C j q).continuousAt hHigh
        let v := upstairsInitialEisensteinSummand Γ C j s q
        have hVV : f =ᶠ[𝓝 (z : ℂ)] v := by
          rw [←UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq z,Filter.EventuallyEq,Filter.eventually_map]
          filter_upwards [hqLocal,hNear] with w hw hwHigh
          change ActualPDE.zeroExtendedLift Γ (originalIncomingCuspWave Γ C j s T) (w : ℂ) =
            upstairsInitialEisensteinSummand Γ C j s q (w : ℂ)
          rw [hw,incomingCuspRadialProfile_eq_power s hwHigh.le,upstairs_initial_eisenstein_summand_apply Γ C j s q]
          rfl
        have hV := upstairs_initial_eisenstein_summand_equation_regular Γ C j s hs0 hs1 q z
        rw [←upstairs_initial_eisenstein_summand_apply Γ C j s q z] at hV
        simp only [Complex.real_smul,Complex.ofReal_neg] at hV
        apply hx
        rw [hEval,(laplacian_congr_nhds hVV).eq_of_nhds,hVV.eq_of_nhds]
        exact sub_eq_zero.mpr hV
  have hSupport := closure_minimal hSupp hCompact.isClosed
  have hFC : HasCompactSupport F := hCompact.of_isClosed_subset (isClosed_tsupport F) hSupport
  refine ⟨F,hF,hF.memLp_of_hasCompactSupport hFC,hSupport,?_⟩
  intro z
  exact congrArg (fun v => v - eigenvalue*u (OrbitSurface.projection Γ z)) (hD z)

/-- Compact forcing for the original incoming wave on the initial
half-plane, with the exact original positive Laplace convention. -/
theorem exists_original_incoming_cusp_compact_force (s : ℂ) (hs : 1 < s.re) {T : ℝ} (hT : C.height j < T) :
    ∃ F : ActualPDE.Surface Γ → ℂ, Continuous F ∧ MemLp F 2 (ActualPDE.surfaceArea Γ) ∧
      tsupport F ⊆ originalCuspTransitionBand Γ C j T ∧
      ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (originalIncomingCuspWave Γ C j s T) z -
        s*(1-s)*originalIncomingCuspWave Γ C j s T (OrbitSurface.projection Γ z) =
          F (OrbitSurface.projection Γ z) :=
  exists_original_incoming_cusp_compact_force_regular Γ C j s
    (by rintro rfl; norm_num at hs) (by rintro rfl; norm_num at hs) hT

#print axioms exists_original_incoming_cusp_compact_force

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
