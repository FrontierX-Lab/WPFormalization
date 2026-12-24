import Papers.WP.Proof.Probability.GaussianRadialTransition
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.PlaneRadialWienerCanonical
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The same three independent Wiener coordinates have the rotated radial
transition from any nonzero initial vector. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

open Set WithLp MeasureTheory ProbabilityTheory WP.V5.Brownian.TangentCoding
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev WienerPath := C(ℝ≥0, ℝ)

/-- The actual anchored increment vector of the three original paths. -/
def originalWienerVector (T : ℝ≥0) (B : RadialWienerCoordinates) : R3 :=
  toLp 2 (fun i => B i T - B i 0)

private theorem measurable_wienerIncrement (T : ℝ≥0) :
    Measurable (fun w : WienerPath => w T-w 0) :=
  (ContinuousMap.measurable_eval T).sub (ContinuousMap.measurable_eval 0)

theorem measurable_originalWienerVector (T : ℝ≥0) : Measurable (originalWienerVector T) := by
  unfold originalWienerVector
  apply (PiLp.continuous_toLp _ _).measurable.comp
  exact measurable_pi_iff.mpr fun i => (measurable_wienerIncrement T).comp (measurable_pi_apply i)

private theorem originalWienerVector_map_pi (T : ℝ≥0) :
    radialWienerCoordinatesLaw.map (originalWienerVector T) =
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2) := by
  let F (B : RadialWienerCoordinates) (i : Fin 3) := B i T-B i 0
  have hF : Measurable F := measurable_pi_iff.mpr fun i =>
    (measurable_wienerIncrement T).comp (measurable_pi_apply i)
  have hL : Measurable (toLp 2 : (Fin 3 → ℝ) → R3) :=
    (PiLp.continuous_toLp _ _).measurable
  have h1 : standardWienerPathLaw.toMeasure.map (fun w : WienerPath => w T-w 0) =
      gaussianReal 0 T := by
    have h := (coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_sub T 0).map_eq
    change standardWienerPathLaw.toMeasure.map (fun w : WienerPath => w T-w 0) =
      gaussianReal 0 (nndist (T:ℝ) 0) at h
    have hDist : nndist (T:ℝ) (0:ℝ) = T := by
      apply NNReal.eq
      change dist (T:ℝ) (0:ℝ) = (T:ℝ)
      rw [Real.dist_eq, sub_zero]
      exact abs_of_nonneg T.property
    rwa [hDist] at h
  have hPi : radialWienerCoordinatesLaw.map F = Measure.pi (fun _ : Fin 3 => gaussianReal 0 T) := by
    unfold radialWienerCoordinatesLaw
    change (Measure.pi (fun _ : Fin 3 => standardWienerPathLaw.toMeasure)).map F = _
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => fun w : WienerPath => w T-w 0)
      (fun _ => (measurable_wienerIncrement T).aemeasurable)]
    simp only [h1]
  change radialWienerCoordinatesLaw.map (toLp 2 ∘ F) = _
  rw [← Measure.map_map hL hF, hPi]

private theorem wienerVector_pi_eq_scaled_gaussian (T : ℝ≥0) :
    (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2) =
      (stdGaussian R3).map (fun u => Real.sqrt (T:ℝ) • u) := by
  let c := Real.sqrt (T:ℝ)
  let f (u : Fin 3 → ℝ) (i : Fin 3) := c * u i
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    measurable_const.mul (measurable_pi_apply i)
  have hL : Measurable (toLp 2 : (Fin 3 → ℝ) → R3) :=
    (PiLp.continuous_toLp _ _).measurable
  have hScale : Measurable (fun u : R3 => c • u) := by fun_prop
  have h1 : (gaussianReal 0 1).map (fun r => c*r) = gaussianReal 0 T := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    apply NNReal.eq
    exact Real.sq_sqrt T.property
  have hPi : (Measure.pi (fun _ : Fin 3 => gaussianReal 0 1)).map f =
      Measure.pi (fun _ : Fin 3 => gaussianReal 0 T) := by
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => fun r => c*r)
      (fun _ => (measurable_const.mul measurable_id).aemeasurable)]
    simp only [h1]
  have hComm : (toLp 2 : (Fin 3 → ℝ) → R3) ∘ f = (fun u : R3 => c • u) ∘ toLp 2 := by
    funext u
    change toLp 2 (c • u) = c • toLp 2 u
    exact toLp_smul _ _ _
  rw [← hPi, Measure.map_map hL hf, hComm, ← Measure.map_map hScale hL, map_pi_eq_stdGaussian]

private theorem gaussianWienerVector_map_isometry (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) :
    ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2)).map e =
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2) := by
  rw [wienerVector_pi_eq_scaled_gaussian]
  let c := Real.sqrt (T:ℝ)
  have hScale : Measurable (fun u : R3 => c • u) := by fun_prop
  have he : Measurable e := e.continuous.measurable
  rw [Measure.map_map he hScale]
  have hComm : e ∘ (fun u : R3 => c • u) = (fun u : R3 => c • u) ∘ e :=
    funext fun u => e.map_smul c u
  rw [hComm, ← Measure.map_map hScale he, stdGaussian_map]

private theorem exists_wiener_axis_alignment (v : R3) (hv : v ≠ 0) :
    ∃ e : R3 ≃ₗᵢ[ℝ] R3, e v = ‖v‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  let w : R3 := ‖v‖⁻¹ • v
  have hv0 := norm_pos_iff.mpr hv
  have hw : ‖w‖ = 1 := by
    rw [show w = ‖v‖⁻¹ • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
  let v₁ : Fin 3 → R3 := fun _ => w
  let s : Set (Fin 3) := {0}
  have hOrtho : Orthonormal ℝ (s.domRestrict v₁) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    have hEq : i = j := Subtype.ext (hi.trans hj.symm)
    change @inner ℝ R3 _ w w = if i=j then 1 else 0
    rw [ite_eq_left hEq, real_inner_self_eq_norm_sq, hw, one_pow]
  obtain ⟨b, hb⟩ := hOrtho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ R3 = Fintype.card (Fin 3))
  let e : R3 ≃ₗᵢ[ℝ] R3 := b.equiv (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl _)
  have hb0 : b 0 = w := hb 0 (by simp [s])
  have hew : e w = EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    change b.equiv (EuclideanSpace.basisFun (Fin 3) ℝ) (Equiv.refl _) w = _
    rw [← hb0, OrthonormalBasis.equiv_apply_basis]
    simp only [Equiv.refl_apply, EuclideanSpace.basisFun_apply]
  have hvw : ‖v‖ • w = v := by rw [show w = ‖v‖⁻¹ • v from rfl,
    smul_smul, mul_inv_cancel₀ hv0.ne', one_smul]
  refine ⟨e, ?_⟩
  calc
    e v = e (‖v‖ • w) := congrArg e hvw.symm
    _ = _ := by rw [e.map_smul, hew]

private theorem gaussian_pi_axis_eq_threeCoordinates (T : ℝ≥0) (x : ℝ) :
    ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2)).map
        (fun u : R3 => ‖x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + u‖) =
      ((gaussianReal x T).prod ((gaussianReal 0 T).prod (gaussianReal 0 T))).map
        (fun p : ℝ × (ℝ × ℝ) => Real.sqrt (p.1^2+(p.2.1^2+p.2.2^2))) := by
  let e : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0
  let F : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let G := Prod.map (fun r : ℝ => x+r) F
  let H (p : ℝ × (ℝ × ℝ)) := Real.sqrt (p.1^2+(p.2.1^2+p.2.2^2))
  let W (u : R3) := ‖x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + u‖
  change ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2)).map W = _
  have he : (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map e =
      (gaussianReal 0 T).prod (Measure.pi (fun _ : Fin 2 => gaussianReal 0 T)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => gaussianReal 0 T) 0).map_eq
  have hF : (Measure.pi (fun _ : Fin 2 => gaussianReal 0 T)).map F =
      (gaussianReal 0 T).prod (gaussianReal 0 T) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 => gaussianReal 0 T)).map_eq
  have hShift : (gaussianReal 0 T).map (fun r => x+r) = gaussianReal x T := by
    simpa only [zero_add] using gaussianReal_map_const_add (μ := 0) (v := T) x
  have hMeas : Measurable (fun r : ℝ => x+r) := by fun_prop
  have hG : Measurable G := hMeas.prodMap F.measurable
  have hH : Measurable H := by unfold H; fun_prop
  have hW : Measurable W := by unfold W; fun_prop
  have hLp : Measurable (toLp 2 : (Fin 3 → ℝ) → R3) :=
    (PiLp.continuous_toLp _ _).measurable
  have hComm : W ∘ toLp 2 = H ∘ G ∘ e := by
    funext u
    change ‖x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + toLp 2 u‖ =
      Real.sqrt ((x+u 0)^2+(u 1^2+u 2^2))
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    congr 1
    simp
    ring
  rw [Measure.map_map hW hLp, hComm]
  change (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map ((H ∘ G) ∘ e) = _
  rw [← Measure.map_map (hH.comp hG) e.measurable, he, ← Measure.map_map hH hG]
  change (((gaussianReal 0 T).prod (Measure.pi (fun _ : Fin 2 => gaussianReal 0 T))).map
    (Prod.map (fun r : ℝ => x+r) F)).map H = _
  rw [← Measure.map_prod_map _ _ hMeas F.measurable, hShift, hF]

/-- The transition at every nonzero initial vector on the original three
Wiener coordinates. The readout uses exactly their anchored increments. -/
theorem originalWienerVector_radial_transition (T : ℝ≥0) (hT : 0 < T) (v : R3)
    (hv : v ≠ 0) :
    radialWienerCoordinatesLaw.map (fun B => ‖v + originalWienerVector T B‖) =
      (killedWienerEndpoint T ‖v‖).withDensity (fun y => ENNReal.ofReal (y/‖v‖)) := by
  obtain ⟨e, he⟩ := exists_wiener_axis_alignment v hv
  let f (u : R3) := ‖v+u‖
  let g (u : R3) := ‖e v+u‖
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hEq : f = g ∘ e := by
    funext u
    change ‖v+u‖ = ‖e v+e u‖
    rw [← e.map_add, e.norm_map]
  change radialWienerCoordinatesLaw.map (f ∘ originalWienerVector T) = _
  rw [← Measure.map_map hf (measurable_originalWienerVector T), originalWienerVector_map_pi, hEq,
    ← Measure.map_map hg e.continuous.measurable, gaussianWienerVector_map_isometry]
  have hG : g = fun u : R3 => ‖‖v‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + u‖ := by
    funext u
    dsimp only [g]
    rw [he]
  rw [hG, gaussian_pi_axis_eq_threeCoordinates]
  exact gaussian_three_coordinate_radial_kernel T hT ‖v‖ (norm_pos_iff.mpr hv)

/-- The exact BES(3) entrance law on the original anchored radial Wiener paths. -/
theorem original_radialWiener_entrance (T : ℝ≥0) (hT : 0 < T) :
    radialWienerCoordinatesLaw.map (fun B => radialWiener B T) =
      (volume.restrict (Ioi (0:ℝ))).withDensity
        (fun y => ENNReal.ofReal (2*y^2/(T:ℝ)) * gaussianPDF 0 T y) := by
  let f (u : R3) := ‖u‖
  have hf : Measurable f := continuous_norm.measurable
  change radialWienerCoordinatesLaw.map (f ∘ originalWienerVector T) = _
  rw [← Measure.map_map hf (measurable_originalWienerVector T), originalWienerVector_map_pi]
  have h0 : f = fun u : R3 => ‖(0:ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + u‖ := by
    funext u
    simp [f]
  rw [h0, gaussian_pi_axis_eq_threeCoordinates]
  exact gaussian_three_coordinate_radial_entrance T hT

/-- The original centered three-coordinate Gaussian endpoint law is
invariant under every spatial linear isometry. -/
theorem gaussianWienerVector_rotation_law (T : ℝ≥0) (e : R3 ≃ₗᵢ[ℝ] R3) :
    ((Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2)).map e =
      (Measure.pi (fun _ : Fin 3 => gaussianReal 0 T)).map (toLp 2) :=
  gaussianWienerVector_map_isometry T e

/-- Align a nonzero physical starting vector with the fixed axis. -/
theorem exists_originalWienerVector_axis_alignment (v : R3) (hv : v ≠ 0) :
    ∃ e : R3 ≃ₗᵢ[ℝ] R3, e v = ‖v‖ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
  exists_wiener_axis_alignment v hv

end WP.Probability.Wiener
