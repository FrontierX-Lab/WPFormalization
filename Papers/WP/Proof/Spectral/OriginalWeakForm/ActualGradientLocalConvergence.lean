import Papers.WP.Proof.Spectral.OriginalWeakForm.ActualGradientLocalBounds
import Papers.WP.Proof.Spectral.OriginalWeakForm.LocalWeakGradientClosure

/-! The actual normalized gradient limit is the strong local Euclidean
`L²` limit of the ordinary coordinate derivatives. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.OriginalWeakForm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))

private theorem isOpen_originalUpperPlane : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A smooth lift in complex coordinates is also smooth in the original real plane. -/
theorem contDiffOn_planeLift_one (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet) :
    ContDiffOn ℝ 1 (planeLift Γ u) upperPlane :=
  hu.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ h => h)

private theorem unnormalize_sq {y : ℝ} (hy : 0 < y) (a : ℂ) :
    y ^ 2 * ‖y⁻¹ • a‖ ^ 2 = ‖a‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy)]
  field_simp

private theorem planeGradientComponent_sub_sq (g g' : ℍ → GradientPair) (j : Fin 2) (z : ℍ) :
    z.im ^ 2 * ‖planeGradientComponent g j (planeCoordinates z) -
      planeGradientComponent g' j (planeCoordinates z)‖ ^ 2 = ‖(g z - g' z) j‖ ^ 2 := by
  rw [planeGradientComponent_coordinates, planeGradientComponent_coordinates, ← smul_sub]
  exact unnormalize_sq z.im_pos ((g z - g' z) j)

/-- The original fundamental-domain density is exactly the square norm of
its normalized two-component representative. -/
theorem normalized_gradientEnergy (g : ℍ → GradientPair) :
    gradientEnergy Γ (planeGradientComponent g 0) (planeGradientComponent g 1) =
      ∫⁻ z in OrbitSurface.fundamentalDomain Γ, ENNReal.ofReal (‖g z‖ ^ 2) := by
  unfold gradientEnergy
  apply lintegral_congr
  intro z
  congr 1
  change z.im ^ 2 * (‖planeGradientComponent g 0 (planeCoordinates z)‖ ^ 2 +
    ‖planeGradientComponent g 1 (planeCoordinates z)‖ ^ 2) = _
  rw [mul_add, planeGradientComponent_coordinates, planeGradientComponent_coordinates,
    unnormalize_sq z.im_pos, unnormalize_sq z.im_pos, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

/-- Integral of the squared norm of an actual `L²` representative. -/
theorem lintegral_norm_sq_eq {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {f : X → E} (hf : MemLp f 2 μ) :
    (∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ) = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  rw [norm_toLp_sq_eq_integral hf, ofReal_integral_eq_lintegral_ofReal]
  · exact hf.integrable_norm_pow (p := 2) (by norm_num)
  · exact Eventually.of_forall fun _ => sq_nonneg _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem compact_plane_gradient_memLp (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (j : Fin 2) {K : Set Plane} (hK : IsCompact K) (hKU : K ⊆ upperPlane) :
    MemLp (planeGradientComponent (normalizedLiftGradient Γ u) j) 2 (volume.restrict K) := by
  let g := planeGradientComponent (normalizedLiftGradient Γ u) j
  have hg : Measurable g := measurable_planeGradientComponent
    (continuous_normalizedLiftGradient Γ u hu).measurable j
  let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hgC : ContinuousOn g upperPlane := by
    have hD := (contDiffOn_planeLift_one Γ u hu).continuousOn_fderiv_of_isOpen isOpen_originalUpperPlane le_rfl
    fin_cases j
    · exact (hD.clm_apply (g := fun _ => ((1, 0) : Plane)) continuousOn_const).congr
        (fun _ hp => (planeGradientComponent_of_smooth Γ u hu hp).1)
    · exact (hD.clm_apply (g := fun _ => ((0, 1) : Plane)) continuousOn_const).congr
        (fun _ hp => (planeGradientComponent_of_smooth Γ u hu hp).2)
  obtain ⟨C,hC⟩ := (hK.image_of_continuousOn (hgC.mono hKU).norm).bddAbove
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  exact (ae_restrict_mem hK.measurableSet).mono fun p hp => hC (mem_image_of_mem _ hp)

private theorem norm_component_le_norm (v : GradientPair) (j : Fin 2) : ‖v j‖ ≤ ‖v‖ := by
  exact (PiLp.norm_apply_le v j)

set_option maxHeartbeats 1200000 in
private theorem local_gradient_difference_bound (j : Fin 2) {K : Set Plane}
    (hK : IsCompact K) (hKU : K ⊆ upperPlane) :
    ∃ N : ℕ, ∀ (u v : ActualPDE.Surface Γ → ℂ)
      (_hu : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
      (_hv : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ v) UpperHalfPlane.upperHalfPlaneSet),
      (∫⁻ z in K, ENNReal.ofReal (‖planeGradientComponent (normalizedLiftGradient Γ u) j z -
        planeGradientComponent (normalizedLiftGradient Γ v) j z‖ ^ 2)) ≤ (N : ℝ≥0∞) *
        ∫⁻ z in OrbitSurface.fundamentalDomain Γ,
          ENNReal.ofReal (‖normalizedLiftGradient Γ u z - normalizedLiftGradient Γ v z‖ ^ 2) := by
  let S := planeCoordinates ⁻¹' K
  have hS := isCompact_preimage_planeCoordinates hK hKU
  obtain ⟨R,hR⟩ := hS.isBounded.subset_closedBall UpperHalfPlane.I
  obtain ⟨N,hN⟩ := normalizedLiftGradient_local_square_bound Γ UpperHalfPlane.I R
  refine ⟨N, fun u v hu hv => ?_⟩
  let A := normalizedLiftGradient Γ u
  let B := normalizedLiftGradient Γ v
  have hSub : normalizedLiftGradient Γ (u - v) = A - B :=
    funext (normalizedLiftGradient_sub Γ u v hu hv)
  have hSmooth : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (u - v))
      UpperHalfPlane.upperHalfPlaneSet := by
    rw [zeroExtendedLift_sub Γ]
    exact hu.sub hv
  have hMeas : Measurable (fun p => ENNReal.ofReal (‖planeGradientComponent A j p -
      planeGradientComponent B j p‖ ^ 2)) := by
    exact (((measurable_planeGradientComponent (continuous_normalizedLiftGradient Γ u hu).measurable j).sub
      (measurable_planeGradientComponent (continuous_normalizedLiftGradient Γ v hv).measurable j)).norm.pow_const 2).ennreal_ofReal
  rw [lintegral_planeCoordinates K hK.measurableSet _ hMeas hKU]
  calc
    _ = ∫⁻ z in S, ENNReal.ofReal (‖(A z - B z) j‖ ^ 2) := by
      apply lintegral_congr
      intro z
      rw [heightSquared, ← ENNReal.ofReal_mul (sq_nonneg z.im), planeGradientComponent_sub_sq]
    _ ≤ ∫⁻ z in closedBall UpperHalfPlane.I R, ENNReal.ofReal (‖A z - B z‖ ^ 2) :=
      (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr (norm_component_le_norm (A z - B z) j))).trans
        (lintegral_mono' (Measure.restrict_mono hR le_rfl) le_rfl)
    _ ≤ _ := by simpa only [hSub, Pi.sub_apply] using hN (u - v) hSmooth

set_option maxHeartbeats 1500000 in
/-- The pointwise limit produced on the original fundamental domain gives
strong local `L²` limits for each of the two original gradient coordinates. -/
theorem ActualFormGradientLimit.localL2Tendsto_gradient {u : ActualPDE.L2Space Γ}
    (W : ActualFormGradientLimit Γ hG u) (j : Fin 2) :
    LocalL2Tendsto upperPlane (fun n => planeGradientComponent (normalizedLiftGradient Γ (W.smooth n)) j)
      (planeGradientComponent W.gradient j) := by
  intro K hK hKU
  let A (n : ℕ) := normalizedLiftGradient Γ (W.smooth n)
  let X (n : ℕ) := planeGradientComponent (A n) j
  let x := planeGradientComponent W.gradient j
  have hS (n : ℕ) : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (W.smooth n))
      UpperHalfPlane.upperHalfPlaneSet := (W.smoothness n).1.of_le (by simp)
  let hX (n : ℕ) := compact_plane_gradient_memLp Γ (W.smooth n) (hS n) j hK hKU
  obtain ⟨N,hN⟩ := local_gradient_difference_bound Γ j hK hKU
  have hBound (i k : ℕ) : ‖(hX i).toLp (X i) - (hX k).toLp (X k)‖ ^ 2 ≤ (N : ℝ) *
      ‖(W.smoothGradientFD i).toLp (A i) - (W.smoothGradientFD k).toLp (A k)‖ ^ 2 := by
    have hb := hN (W.smooth i) (W.smooth k) (hS i) (hS k)
    change (∫⁻ z in K, ENNReal.ofReal (‖(X i - X k) z‖ ^ 2)) ≤ (N : ℝ≥0∞) *
      ∫⁻ z in OrbitSurface.fundamentalDomain Γ, ENNReal.ofReal (‖(A i - A k) z‖ ^ 2) at hb
    rw [lintegral_norm_sq_eq ((hX i).sub (hX k)),
      lintegral_norm_sq_eq ((W.smoothGradientFD i).sub (W.smoothGradientFD k)),
      MemLp.toLp_sub, MemLp.toLp_sub] at hb
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hb
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)] using ht
  have hC : CauchySeq (fun n => (hX n).toLp (X n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    let δ := ε / (1 + (N : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hSmall : (N : ℝ) * δ ^ 2 ≤ ε ^ 2 := by
      dsimp only [δ]
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have hN₀ : (0 : ℝ) ≤ N := by positivity
      nlinarith [mul_nonneg (sq_nonneg ε) (sq_nonneg (N : ℝ)), mul_nonneg (sq_nonneg ε) hN₀]
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp W.tendstoGradientFD.cauchySeq δ hδ
    refine ⟨k, fun i hi j hj => ?_⟩
    have hSmall' := hk i hi j hj
    rw [dist_eq_norm] at hSmall' ⊢
    apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
    by_cases hNzero : N = 0
    · have hb := hBound i j
      simp only [hNzero, Nat.cast_zero, zero_mul] at hb
      exact hb.trans_lt (sq_pos_of_pos hε)
    · exact (hBound i j).trans_lt ((mul_lt_mul_of_pos_left
        ((sq_lt_sq₀ (norm_nonneg _) hδ.le).mpr hSmall') (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNzero))).trans_le hSmall)
  have hAe : ∀ᵐ p ∂volume.restrict upperPlane,
      Tendsto (fun n => X n p) atTop (𝓝 (x p)) := by
    apply ae_planeCoordinates
    filter_upwards [W.pointwise] with z hz
    simp only [X, x, planeGradientComponent_coordinates]
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) j).const_smul (z.im⁻¹ : ℝ)).tendsto
      (W.gradient z)).comp hz
  refine ⟨hX, memLp_and_tendsto_toLp_of_cauchy_ae x X hX hC ?_⟩
  exact (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hKU le_rfl)).ae_le hAe

end WP.V5.Spectral.OriginalWeakForm
