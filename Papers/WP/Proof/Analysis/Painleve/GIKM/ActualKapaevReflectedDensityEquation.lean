import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevReflectedJumpAlgebra
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevResidualReflectionDensity
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualFiveComponentBoundaryReflection
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentCorrection

/-! Reflection carries the original physical five-component density equation from (i) to zero. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex AddCircle Filter Matrix MeasureTheory Set PainleveCauchyActual PainleveKapaevActual
open scoped ComplexConjugate NNReal

private instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

private abbrev angularMeasure : Measure (AddCircle (1 : ℝ)) := haarAddCircle
private abbrev rayMeasure : Measure ℝ := volume.restrict (Ioi 0)

private theorem projected_trace_jump_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) (f : KapaevFiveComponentMatrixDensity ρ)
    (p : KapaevFiveComponentDensity ρ → Lp ℂ 2 μ)
    (hSub : ∀ J K, p (J - K) = p J - p K) (phase : X → ℂ)
    (hPhase : ∀ i j, ∀ᵐ t ∂μ,
      p (kapaevFiveComponentPhysicalDensity h (f i j)) t = p (f i j) t * phase t) :
    ∀ᵐ t ∂μ,
      contourDensityMatrixAt (fun i j => p (kapaevFiveComponentMatrixBoundary h true f i j)) t -
        contourDensityMatrixAt (fun i j => p (kapaevFiveComponentMatrixBoundary h false f i j)) t =
          phase t • contourDensityMatrixAt (fun i j => p (f i j)) t := by
  apply contour_density_sub_eq_phase_ae phase
  intro i j
  have hj := congrArg p (kapaevFiveComponentBoundary_jump h (f i j))
  rw [hSub] at hj
  filter_upwards [hPhase i j] with t ht
  change (p (kapaevFiveComponentBoundary h true (f i j)) -
    p (kapaevFiveComponentBoundary h false (f i j))) t = _
  rw [hj, ht, mul_comm]

private theorem originalExterior_density_squareZero_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (side : Bool) :
    ∀ᵐ s ∂rayMeasure,
      let p (f : KapaevFiveComponentDensity ρ) := if side then f.1.1.2.1 else f.1.1.2.2
      let W := contourDensityMatrixAt (fun i j => p (kapaevFiveComponentResidualDensity h I i j)) s
      W * W = 0 := by
  let p (f : KapaevFiveComponentDensity ρ) := if side then f.1.1.2.1 else f.1.1.2.2
  let ε : ℝ := if side then 1 else -1
  let J (s : ℝ) := kapaevPhysicalExteriorHalfJump a ε (ρ + s) 0 (kapaevExteriorStokesResidual I)
  have hAE (i j : Fin 2) : ∀ᵐ s ∂rayMeasure,
      p (kapaevFiveComponentResidualDensity h I i j) s = J s i j := by
    cases side
    · exact (exteriorResidual_eq_ae h I i j).2
    · exact (exteriorResidual_eq_ae h I i j).1
  have hE : ε ^ 2 = 1 := by cases side <;> norm_num [ε]
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hAE i),
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := (0 : ℝ)))]
    with s hRead hs
  have hEq : contourDensityMatrixAt (fun i j => p (kapaevFiveComponentResidualDensity h I i j)) s =
      J s := by
    ext i j
    exact hRead i j
  change _ * _ = 0
  rw [hEq]
  exact kapaevOriginalExteriorHalfJump_sq_eq_zero h.positiveScale hE (add_pos h.positiveRadius hs)

private theorem originalPositive_density_squareZero_ae {a ρ : ℝ} (h : KapaevMixedContourScale a ρ) :
    ∀ᵐ s ∂kapaevPositiveAiryTailMeasure ρ,
      let W := contourDensityMatrixAt (fun i j => (kapaevFiveComponentResidualDensity h I i j).2) s
      W * W = 0 := by
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
      kapaevPositiveAiryTailResidualDensity_ae h i j,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := (0 : ℝ)) (b := 3 - ρ))]
    with s hRead hs
  have hEq :
      contourDensityMatrixAt (fun i j => (kapaevFiveComponentResidualDensity h I i j).2) s =
        Matrix.of (fun i j => kapaevPositiveAiryTailResidualEntry a ρ i j s) := by
    ext i j
    exact hRead i j
  change _ * _ = 0
  rw [hEq]
  exact (kapaevOriginalPositiveHalfJump_reflect h hs).2

/-- A solution of the original normalized density equation at multiplier (i) reflects to the
same original equation at multiplier zero. -/
theorem kapaevFiveComponentReflected_densityEquation {a ρ : ℝ} (h : KapaevMixedContourScale a ρ)
    (f : KapaevFiveComponentMatrixDensity ρ) {b c : ℝ≥0}
    (hb : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h I i j) b)
    (hc : ∀ i j, KapaevFiveComponentJumpBound (kapaevFiveComponentResidualDensity h 0 i j) c)
    (hf : f = kapaevFiveComponentResidualDensity h I +
      mulKapaevFiveComponentJump (kapaevFiveComponentMatrixBoundary h false f)
        (kapaevFiveComponentResidualDensity h I) hb) :
    let g : KapaevFiveComponentMatrixDensity ρ := fun i j => kapaevFiveComponentReflectedDensity (f i j)
    g = kapaevFiveComponentResidualDensity h 0 +
      mulKapaevFiveComponentJump (kapaevFiveComponentMatrixBoundary h false g)
        (kapaevFiveComponentResidualDensity h 0) hc := by
  let g : KapaevFiveComponentMatrixDensity ρ := fun i j => kapaevFiveComponentReflectedDensity (f i j)
  let u := kapaevFiveComponentMatrixBoundary h false f
  let up := kapaevFiveComponentMatrixBoundary h true f
  let v := kapaevFiveComponentMatrixBoundary h false g
  let w := kapaevFiveComponentResidualDensity h I
  let z := kapaevFiveComponentResidualDensity h 0
  let rhs := z + mulKapaevFiveComponentJump v z hc
  have hZ (i j : Fin 2) : kapaevFiveComponentReflectedDensity (w i j) = z i j :=
    kapaevFiveComponentResidualDensity_reflect h i j
  let Pcircle (F : KapaevFiveComponentMatrixDensity ρ) : ContourMatrixDensity angularMeasure :=
    fun i j => (F i j).1.1.1
  let Psaddle (F : KapaevFiveComponentMatrixDensity ρ) : ContourMatrixDensity (volume : Measure ℝ) :=
    fun i j => (F i j).1.2
  let Ppos (F : KapaevFiveComponentMatrixDensity ρ) : ContourMatrixDensity rayMeasure :=
    fun i j => (F i j).1.1.2.1
  let Pneg (F : KapaevFiveComponentMatrixDensity ρ) : ContourMatrixDensity rayMeasure :=
    fun i j => (F i j).1.1.2.2
  let Ptail (F : KapaevFiveComponentMatrixDensity ρ) : ContourMatrixDensity (kapaevPositiveAiryTailMeasure ρ) :=
    fun i j => (F i j).2
  have hCircle : Pcircle g = Pcircle rhs := by
    change Pcircle g = Pcircle z + mulContourMatrixJump (Pcircle v) (Pcircle z)
      (fun i j => (hc i j).four.turning.circle)
    apply contour_density_equation_of_ae
    have hProj : Pcircle f = Pcircle w + mulContourMatrixJump (Pcircle u) (Pcircle w)
        (fun i j => (hb i j).four.turning.circle) := congrArg Pcircle hf
    refine contour_density_same_orientation_ae (f := Pcircle f) (u := Pcircle u)
      (w := Pcircle w) (g := Pcircle g) (v := Pcircle v) (z := Pcircle z)
      (Measure.measurePreserving_neg angularMeasure)
      (contour_density_equation_ae (fun i j => (hb i j).four.turning.circle)
        hProj) ?_ ?_ ?_
    · exact fun i j => kapaevFiveComponentReflectedDensity_circle_ae (f i j)
    · exact fun i j => kapaevFiveComponentBoundary_reflect_circle h false (f i j)
    · intro i j
      have he := kapaevFiveComponentReflectedDensity_circle_ae (w i j)
      rw [hZ i j] at he
      exact he
  have hSaddle : Psaddle g = Psaddle rhs := by
    change Psaddle g = Psaddle z + mulContourMatrixJump (Psaddle v) (Psaddle z)
      (fun i j => (hc i j).four.saddle)
    apply contour_density_equation_of_ae
    have hProj : Psaddle f = Psaddle w + mulContourMatrixJump (Psaddle u) (Psaddle w)
        (fun i j => (hb i j).four.saddle) := congrArg Psaddle hf
    refine contour_density_same_orientation_ae (f := Psaddle f) (u := Psaddle u)
      (w := Psaddle w) (g := Psaddle g) (v := Psaddle v) (z := Psaddle z)
      (Measure.measurePreserving_neg (volume : Measure ℝ))
      (contour_density_equation_ae (fun i j => (hb i j).four.saddle) hProj) ?_ ?_ ?_
    · exact fun i j => kapaevFiveComponentReflectedDensity_saddle_ae (f i j)
    · exact fun i j => kapaevFiveComponentBoundary_reflect_saddle h false (f i j)
    · intro i j
      have he := kapaevFiveComponentReflectedDensity_saddle_ae (w i j)
      rw [hZ i j] at he
      exact he
  have hPos : Ppos g = Ppos rhs := by
    change Ppos g = Ppos z + mulContourMatrixJump (Ppos v) (Ppos z)
      (fun i j => (hc i j).four.turning.positive)
    apply contour_density_equation_of_ae
    have hProj : Pneg f = Pneg w + mulContourMatrixJump (Pneg u) (Pneg w)
        (fun i j => (hb i j).four.turning.negative) := congrArg Pneg hf
    refine contour_density_reversed_normal_ae (f := Pneg f) (lower := Pneg u)
      (upper := Pneg up) (w := Pneg w) (g := Ppos g) (v := Ppos v) (z := Ppos z)
      (contour_density_equation_ae (fun i j => (hb i j).four.turning.negative) hProj)
      (projected_trace_jump_ae h f (fun D => D.1.1.2.2) (fun _ _ => rfl)
        (fun s => kapaevExteriorHalfPhase a (-1) (ρ + s))
        (fun i j => kapaevMixedPhysicalDensity_rayNeg_ae h (f i j).1))
      (originalExterior_density_squareZero_ae h false) ?_ ?_ ?_
    · exact fun i j => kapaevFiveComponentReflectedDensity_leftPositive_ae (f i j)
    · exact fun i j => kapaevFiveComponentBoundary_reflect_leftPositive h false (f i j)
    · intro i j
      have he := kapaevFiveComponentReflectedDensity_leftPositive_ae (w i j)
      rw [hZ i j] at he
      exact he
  have hNeg : Pneg g = Pneg rhs := by
    change Pneg g = Pneg z + mulContourMatrixJump (Pneg v) (Pneg z)
      (fun i j => (hc i j).four.turning.negative)
    apply contour_density_equation_of_ae
    have hProj : Ppos f = Ppos w + mulContourMatrixJump (Ppos u) (Ppos w)
        (fun i j => (hb i j).four.turning.positive) := congrArg Ppos hf
    refine contour_density_reversed_normal_ae (f := Ppos f) (lower := Ppos u)
      (upper := Ppos up) (w := Ppos w) (g := Pneg g) (v := Pneg v) (z := Pneg z)
      (contour_density_equation_ae (fun i j => (hb i j).four.turning.positive) hProj)
      (projected_trace_jump_ae h f (fun D => D.1.1.2.1) (fun _ _ => rfl)
        (fun s => kapaevExteriorHalfPhase a 1 (ρ + s))
        (fun i j => kapaevMixedPhysicalDensity_rayPos_ae h (f i j).1))
      (originalExterior_density_squareZero_ae h true) ?_ ?_ ?_
    · exact fun i j => kapaevFiveComponentReflectedDensity_leftNegative_ae (f i j)
    · exact fun i j => kapaevFiveComponentBoundary_reflect_leftNegative h false (f i j)
    · intro i j
      have he := kapaevFiveComponentReflectedDensity_leftNegative_ae (w i j)
      rw [hZ i j] at he
      exact he
  have hTail : Ptail g = Ptail rhs := by
    change Ptail g = Ptail z + mulContourMatrixJump (Ptail v) (Ptail z) (fun i j => (hc i j).positive)
    apply contour_density_equation_of_ae
    have hProj : Ptail f = Ptail w + mulContourMatrixJump (Ptail u) (Ptail w)
        (fun i j => (hb i j).positive) := congrArg Ptail hf
    refine contour_density_reversed_normal_ae (f := Ptail f) (lower := Ptail u)
      (upper := Ptail up) (w := Ptail w) (g := Ptail g) (v := Ptail v) (z := Ptail z)
      (contour_density_equation_ae (fun i j => (hb i j).positive) hProj)
      (projected_trace_jump_ae h f Prod.snd (fun _ _ => rfl)
        (kapaevPositiveAiryTailHalfPhase a ρ)
        (fun i j => kapaevPositiveTailPhysicalDensity_ae h (f i j).2))
      (originalPositive_density_squareZero_ae h) ?_ ?_ ?_
    · exact fun i j => kapaevFiveComponentReflectedDensity_positive_ae (f i j)
    · exact fun i j => kapaevFiveComponentBoundary_reflect_positive h false (f i j)
    · intro i j
      have he := kapaevFiveComponentReflectedDensity_positive_ae (w i j)
      rw [hZ i j] at he
      exact he
  change g = rhs
  funext i j
  exact Prod.ext (Prod.ext (Prod.ext (congrFun (congrFun hCircle i) j)
    (Prod.ext (congrFun (congrFun hPos i) j) (congrFun (congrFun hNeg i) j)))
    (congrFun (congrFun hSaddle i) j)) (congrFun (congrFun hTail i) j)

end WP.Analysis.PainleveKapaevSaddleActual
