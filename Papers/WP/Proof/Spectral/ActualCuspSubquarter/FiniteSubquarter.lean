import Papers.WP.Proof.Spectral.ActualCuspSubquarter.SmoothEigenspan
import Papers.WP.Proof.Spectral.ActualLaplacian.GlobalEnergy.SmoothGraphEnergy
import Papers.WP.Proof.Spectral.OperatorFormCore.FiniteSpectralCutoff
import Papers.WP.Proof.Spectral.ActualCuspSubquarter.LocalizedEnergy
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.SmoothGradientCompact

/-! Finite subquarter spectrum on the literal finite-area closed operator.
The only linear conditions used are the means on its original cusp seams. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.OperatorFormCore WP.V5.Spectral.CuspRadialEnergy
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.CriticalTrials
open PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable (hG : GraphSingleValued (closedDifferentialGraph Γ))

local notation "A" => laplacian Γ hG

omit [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] in
private theorem intervalIntegrable_actual_unit_cusp_seam
    (P : SL(2, ℝ)) (u : ActualPDE.Surface Γ → ℂ)
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    IntervalIntegrable (fun x : ℝ => u (actualUnitCuspHeightProjection Γ P (x, 1))) volume 0 1 := by
  have hFrame := frameLift_contDiffOn Γ u P (hu.1.of_le (by simp))
  have hCoord : Continuous (fun x : ℝ => physicalCoordinate 0 (x, (1 : ℝ))) := by
    unfold physicalCoordinate
    fun_prop
  have hIm (x : ℝ) : physicalCoordinate 0 (x, (1 : ℝ)) ∈ UpperHalfPlane.upperHalfPlaneSet := by
    change 0 < (physicalCoordinate 0 (x, (1 : ℝ))).im
    norm_num [physicalCoordinate]
  have h := hFrame.continuousOn.comp_continuous hCoord hIm
  apply (h.congr ?_).intervalIntegrable
  intro x
  exact frameLift_physical Γ u P 0 (x, 1)

/-- The original finite-area Laplacian has finitely many positive
eigenvalues strictly below one quarter. -/
theorem finite_actual_positive_subquarter_eigenvalues :
    Set.Finite {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧ IsEigenvalue A lam} := by
  classical
  let S := {lam : ℝ | 0 < lam ∧ lam < 1 / 4 ∧ IsEigenvalue A lam}
  let W := realEigenspan A S
  let R := actualEigenspanRepresentative Γ hG S
  have hFin := (measure_lt_top (ActualPDE.surfaceArea Γ) univ).ne
  let X := ParabolicCuspClass Γ
  let : Finite X := finite_parabolicCuspClass Γ hFin
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨g, P, hClass, hFrame, _, _, _⟩ := actual_complete_unit_cusp_charts Γ
  obtain ⟨K, χ, B, hK, hB, hLocal⟩ := exists_actual_subquarter_localizer Γ hFin g P hClass hFrame
  have hR (p : W) := actualEigenspanRepresentative_spec Γ hG S p
  have hSlice (p : W) (c : X) :
      IntervalIntegrable (fun x : ℝ => R p (actualUnitCuspHeightProjection Γ (P c) (x, 1)))
        volume 0 1 := by
    obtain ⟨_, hu, _, _, _, _⟩ := hR p
    exact intervalIntegrable_actual_unit_cusp_seam Γ (P c) (R p) hu
  let T : W →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun p c => actualUnitCuspMean Γ (P c) (R p)
      map_add' := fun p q => by
        ext c
        change actualUnitCuspMean Γ (P c) (R (p + q)) =
          actualUnitCuspMean Γ (P c) (R p) + actualUnitCuspMean Γ (P c) (R q)
        rw [map_add, actualUnitCuspMean, actualUnitCuspMean, actualUnitCuspMean]
        exact intervalIntegral.integral_add (hSlice p c) (hSlice q c)
      map_smul' := fun a p => by
        ext c
        change actualUnitCuspMean Γ (P c) (R (a • p)) = a • actualUnitCuspMean Γ (P c) (R p)
        rw [map_smul, actualUnitCuspMean, actualUnitCuspMean]
        exact intervalIntegral.integral_smul a _ }
  let F (p : T.ker) (q : ActualPDE.Surface Γ) := χ q * R p.val q
  have hP (p : T.ker) (hp : p ≠ 0) :
      ∃ hf : ActualPDE.IsSmoothSquareIntegrable Γ (F p), tsupport (F p) ⊆ K ∧
        0 < ‖hf.2.toLp (F p)‖ ^ 2 ∧
        let hF1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (F p)) UpperHalfPlane.upperHalfPlaneSet :=
          hf.1.of_le (by simp)
        Integrable (complexSurfaceGradientDensity Γ (F p) hF1) (ActualPDE.surfaceArea Γ) ∧
        (∫ q, complexSurfaceGradientDensity Γ (F p) hF1 q ∂ActualPDE.surfaceArea Γ) ≤
          B * ‖hf.2.toLp (F p)‖ ^ 2 := by
    obtain ⟨v, hu, hv, hU, hV, hDiff⟩ := hR p.val
    let u := R p.val
    let p' : (A).domain := p.val.val
    have hp' : p' ≠ 0 := by
      intro h
      exact hp (Subtype.ext (Subtype.ext (show p.val.val = (0 : (A).domain) from h)))
    have hW : p' ∈ W := p.val.property
    have hStrict := realEigenspan_energy_lt A (laplacian_selfAdjoint Γ hG) S (1 / 4)
      (fun _ hlam => hlam.2.1) hW hp'
    have hGraph := actual_smooth_graph_gradient_energy_le Γ u v hu hv hDiff
    have hB' := hGraph.2
    rw [hU, hV] at hB'
    have hStrict' :
        (∫ q, complexSurfaceGradientDensity Γ u (hu.1.of_le (by simp)) q ∂ActualPDE.surfaceArea Γ) <
          (1 / 4) * ‖hu.2.toLp u‖ ^ 2 := by
      rw [hU]
      exact hB'.trans_lt hStrict
    have hSeam (c : X) : actualUnitCuspMean Γ (P c) u = 0 :=
      congrFun (LinearMap.mem_ker.mp p.property) c
    exact hLocal u hu (hu.1.of_le (by simp)) hGraph.1 hStrict' hSeam
  have hF0 : F 0 = 0 := by
    funext q
    change χ q * R (0 : W) q = 0
    rw [map_zero]
    simp
  have hLpFn (p : T.ker) : MemLp (F p) 2 (ActualPDE.surfaceArea Γ) := by
    by_cases hp : p = 0
    · rw [hp, hF0]
      exact MemLp.zero
    · exact ((hP p hp).choose).2
  let Q : T.ker →ₗ[ℂ] H Γ :=
    { toFun := fun p => (hLpFn p).toLp (F p)
      map_add' := fun p q => by
        have hf : F (p + q) = F p + F q := by
          funext x
          change χ x * R (p.val + q.val) x = χ x * R p.val x + χ x * R q.val x
          rw [map_add, Pi.add_apply, mul_add]
        rw [show (hLpFn (p+q)).toLp (F (p+q)) = ((hLpFn p).add (hLpFn q)).toLp (F p + F q)
          from MemLp.toLp_congr _ _ (EventuallyEq.of_eq hf), MemLp.toLp_add]
      map_smul' := fun a p => by
        have hf : F (a • p) = a • F p := by
          funext x
          change χ x * R (a • p.val) x = a * (χ x * R p.val x)
          rw [map_smul, Pi.smul_apply, smul_eq_mul]
          ring
        rw [show (hLpFn (a • p)).toLp (F (a • p)) = ((hLpFn p).const_smul a).toLp (a • F p)
          from MemLp.toLp_congr _ _ (EventuallyEq.of_eq hf), MemLp.toLp_const_smul a (hLpFn p)]
        rfl }
  have hInj (p : T.ker) (hQ : Q p = 0) : p = 0 := by
    by_contra hp
    obtain ⟨hf, _, hPos, _, _⟩ := hP p hp
    change (hLpFn p).toLp (F p) = 0 at hQ
    rw [show hf.2.toLp (F p) = (hLpFn p).toLp (F p) from rfl, hQ, norm_zero] at hPos
    norm_num at hPos
  have hTot : TotallyBounded {y : H Γ | ∃ p : T.ker, Q p = y ∧ ‖y‖ ≤ 1} := by
    let C := 1 + B
    apply (totallyBounded_actual_compact_smooth_gradient Γ K hK C).subset
    rintro y ⟨p, rfl, hy⟩
    have hC : 1 ≤ C := by dsimp only [C]; linarith
    have hCSq : 1 ≤ C ^ 2 := by nlinarith only [sq_nonneg (C-1), hC]
    have hSq : ‖Q p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
    by_cases hp : p = 0
    · subst p
      rw [map_zero]
      have hU := smoothSquareIntegrable_zero Γ
      let hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ (0 : ActualPDE.Surface Γ → ℂ))
          UpperHalfPlane.upperHalfPlaneSet := hU.1.of_le (by simp)
      have he : complexSurfaceGradientDensity Γ (0 : ActualPDE.Surface Γ → ℂ) hC1 = 0 := by
        funext q
        obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
        rw [complexSurfaceGradientDensity_projection, zeroExtendedLift_zero, fderiv_zero]
        simp
      refine ⟨0, hU, hC1, MemLp.toLp_zero _, by simp, ?_, ?_, ?_⟩
      · simpa using (sq_nonneg C)
      · rw [he]
        exact integrable_zero _ _ _
      · rw [he]
        simpa using (sq_nonneg C)
    · obtain ⟨hf, hSupp, hPos, hInt, hE⟩ := hP p hp
      have heq : hf.2.toLp (F p) = Q p := rfl
      refine ⟨F p, hf, hf.1.of_le (by simp), heq, hSupp, hSq.trans hCSq, hInt, ?_⟩
      rw [heq] at hE
      exact hE.trans ((mul_le_of_le_one_right hB hSq).trans (by
        dsimp only [C]; nlinarith only [sq_nonneg B, hB]))
  let : FiniteDimensional ℂ W :=
    finiteDimensional_of_compact_cutoff_on_finite_constraint_kernel T Q hInj hTot
  exact finite_of_finiteDimensional_realEigenspan A (laplacian_selfAdjoint Γ hG) S
    (fun _ hlam => hlam.2.2)

end WP.V5.Task2.CriticalMoving.ActualOperator
