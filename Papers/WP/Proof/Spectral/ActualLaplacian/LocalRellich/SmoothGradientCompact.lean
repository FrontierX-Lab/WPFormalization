import Math.Analysis.CompactPositiveMinmax.ComplexPlaneRellich
import Math.Analysis.CompactPositiveMinmax.LocalizedCompactOperator
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreCutoffBounds
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CutoffMassComparison
import Papers.WP.Proof.Geometry.ActualComplexCollarEnergy.ComplexGradientDensity

/-! Rellich on a fixed compact subset of the original quotient using only
the actual (L^2) mass and first derivative. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Metric Set
open scoped ContDiff UpperHalfPlane MatrixGroups NNReal ENNReal Topology

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Analysis.CompactMinmax WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem smooth_square_integrable_continuous {u : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) : Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have h := hu.1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun z ↦ z.im_pos)
  refine h.congr (fun z ↦ ?_)
  exact dite_eq_left z.im_pos

private theorem restrict_preserves_supported_distance
    (K : Set (ActualPDE.Surface Γ)) (hK : MeasurableSet K)
    {u v : ActualPDE.Surface Γ → ℂ}
    (hu : MemLp u 2 (ActualPDE.surfaceArea Γ)) (hv : MemLp v 2 (ActualPDE.surfaceArea Γ))
    (hUs : tsupport u ⊆ K) (hVs : tsupport v ⊆ K) :
    dist (hu.toLp u) (hv.toLp v) =
      dist (quotientL2Restrict Γ K (hu.toLp u)) (quotientL2Restrict Γ K (hv.toLp v)) := by
  have hDiff : hu.toLp u - hv.toLp v = (hu.sub hv).toLp (u - v) :=
    (MemLp.toLp_sub hu hv).symm
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, hDiff]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [quotientL2Restrict_toLp Γ K (hu.sub hv), complexLp_norm_sq_eq_integral,
    complexLp_norm_sq_eq_integral]
  have hI := (memLp_two_iff_integrable_sq_norm (hu.sub hv).aestronglyMeasurable).mp (hu.sub hv)
  have hz : (∫ p in Kᶜ, ‖(u - v) p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (μ := ActualPDE.surfaceArea Γ) hK.compl] with p hp
    have huZ : u p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hUs h))
    have hvZ : v p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hp (hVs h))
    simp only [Pi.sub_apply, huZ, hvZ, sub_self, norm_zero, zero_pow two_ne_zero]
  rw [← integral_add_compl hK hI, hz, add_zero]

set_option maxHeartbeats 1100000 in
/-- Uniform bounds on the original mass and actual gradient give total
boundedness after restriction to any compact part of the original quotient. -/
theorem totallyBounded_actual_restricted_smooth_gradient
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (C : ℝ) :
    TotallyBounded (quotientL2Restrict Γ K '' {v : H Γ |
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
        hu.2.toLp u = v ∧ ‖v‖ ^ 2 ≤ C ^ 2 ∧
        Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ) ∧
        (∫ q, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2}) := by
  let o := UpperHalfPlane.I
  obtain ⟨R, hKT⟩ := hK.isBounded.subset_closedBall (OrbitSurface.projection Γ o)
  obtain ⟨χ, hχ, hχS, hOne, M, E, hM, hE, hBound⟩ :=
    exists_surface_smooth_cutoff_bounds Γ o R C
  obtain ⟨a, ha, hComparison⟩ := exists_quotient_restricted_mass_le_cutoff Γ o R K hKT χ hOne
  let Cut := ((↑) : ℍ → ℂ) '' closedBall o (R + 1)
  have hCut : IsCompact Cut := (isCompact_closedBall _ _).image UpperHalfPlane.continuous_coe
  obtain ⟨R', hCutB⟩ := hCut.isBounded.subset_closedBall (0 : ℂ)
  let S := {v : H Γ |
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
        hu.2.toLp u = v ∧ ‖v‖ ^ 2 ≤ C ^ 2 ∧
        Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ) ∧
        (∫ q, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2}
  choose u hu hC1 hU hNorm hEI hEBound using fun p : S ↦ p.property
  let F (p : S) (z : ℂ) : ℂ := (χ z : ℂ) * ActualPDE.zeroExtendedLift Γ (u p) z
  have hCutoff (p : S) : ContDiff ℝ ∞ (F p) ∧ HasCompactSupport (F p) ∧
      tsupport (F p) ⊆ tsupport χ ∧ (∫ z, ‖F p z‖ ^ 2) ≤ M ∧
      (∫ z, ‖fderiv ℝ (F p) z‖ ^ 2) ≤ E := by
    have hNonneg (q : ActualPDE.Surface Γ) :
        0 ≤ complexSurfaceGradientDensity Γ (u p) (hC1 p) q := by
      obtain ⟨w, rfl⟩ := OrbitSurface.projection_surjective Γ q
      rw [complexSurfaceGradientDensity_projection]
      positivity
    exact hBound (u p) (hu p) (by rw [hU p]; exact hNorm p) _
      (continuous_complexSurfaceGradientDensity Γ (u p) (hC1 p)) (hEI p) hNonneg
      (complexSurfaceGradientDensity_projection Γ (u p) (hC1 p)) (hEBound p)
  have hLp (p : S) : MemLp (F p) 2 volume :=
    (hCutoff p).1.continuous.memLp_of_hasCompactSupport (hCutoff p).2.1
  let lift (p : S) : Lp ℂ 2 (volume : Measure ℂ) := (hLp p).toLp (F p)
  have hLift : TotallyBounded (range lift) := by
    apply totallyBounded_of_complex_plane_smooth_energy _ (R := R') (M := Real.sqrt M)
      (Λ := Real.sqrt E) (Real.sqrt_nonneg _)
    · rintro _ ⟨p, rfl⟩
      rw [← Real.sqrt_sq (norm_nonneg _)]
      apply Real.sqrt_le_sqrt
      change ‖(hLp p).toLp (F p)‖ ^ 2 ≤ M
      rw [complexLp_norm_sq_eq_integral (hLp p)]
      exact (hCutoff p).2.2.2.1
    · rintro _ ⟨p, rfl⟩
      refine ⟨F p, (hCutoff p).1.of_le (by simp),
        (hCutoff p).2.2.1.trans (hχS.trans hCutB), (hLp p).coeFn_toLp.symm, ?_⟩
      rw [Real.sq_sqrt hE]
      exact (hCutoff p).2.2.2.2
  let mass (p : S) := quotientL2Restrict Γ K p.val
  have hDist (p q : S) : dist (mass p) (mass q) ≤ a⁻¹ * dist (lift p) (lift q) := by
    have h := hComparison (u p) (u q) (smooth_square_integrable_continuous Γ (hu p))
      (smooth_square_integrable_continuous Γ (hu q)) (hu p).2 (hu q).2
      (hCutoff p).1.continuous (hCutoff q).1.continuous (hLp p) (hLp q)
    rwa [hU p,hU q] at h
  let weight : ℝ≥0 := ⟨a⁻¹, inv_nonneg.mpr ha.le⟩
  have hTotal : TotallyBounded (range mass) :=
    totallyBounded_of_finite_local_masses mass (fun _ : Fin 1 ↦ lift) (fun _ ↦ weight)
      (fun _ ↦ hLift) (fun p q ↦ by
        change dist (mass p) (mass q) ≤ ∑ _ : Fin 1, (weight : ℝ) * dist (lift p) (lift q)
        rw [Fin.sum_univ_one]
        exact hDist p q)
  apply hTotal.subset
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨⟨p,hp⟩,rfl⟩

set_option maxHeartbeats 1100000 in
-- The bound uses the same local lift and original quotient mass on the full support.
/-- Fixed support and a uniform bound on the original mass and actual gradient
give total boundedness in the original, unrestricted quotient L² space. -/
theorem totallyBounded_actual_compact_smooth_gradient
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (C : ℝ) :
    TotallyBounded {v : H Γ |
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
        hu.2.toLp u = v ∧ tsupport u ⊆ K ∧ ‖v‖ ^ 2 ≤ C ^ 2 ∧
        Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ) ∧
        (∫ q, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2} := by
  let S := {v : H Γ |
      ∃ (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
        (hC1 : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet),
        hu.2.toLp u = v ∧ tsupport u ⊆ K ∧ ‖v‖ ^ 2 ≤ C ^ 2 ∧
        Integrable (complexSurfaceGradientDensity Γ u hC1) (ActualPDE.surfaceArea Γ) ∧
        (∫ q, complexSurfaceGradientDensity Γ u hC1 q ∂ActualPDE.surfaceArea Γ) ≤ C ^ 2}
  let m (v : S) := quotientL2Restrict Γ K v.val
  have hm : TotallyBounded (range m) := (totallyBounded_actual_restricted_smooth_gradient Γ K hK C).subset <| by
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,hu,hC1,hEq,_,hNorm,hI,hE⟩ := v.property
    exact ⟨v.val,⟨u,hu,hC1,hEq,hNorm,hI,hE⟩,rfl⟩
  have hDist (u v : S) : dist u.val v.val ≤ dist (m u) (m v) := by
    obtain ⟨f,hf,_,hF,hFS,_,_,_⟩ := u.property
    obtain ⟨g,hg,_,hG,hGS,_,_,_⟩ := v.property
    change dist u.val v.val ≤ dist (quotientL2Restrict Γ K u.val) (quotientL2Restrict Γ K v.val)
    rw [←hF,←hG]
    exact (restrict_preserves_supported_distance Γ K hK.isClosed.measurableSet hf.2 hg.2 hFS hGS).le
  let weight : ℝ≥0 := 1
  have hTotal : TotallyBounded (range (Subtype.val : S → H Γ)) :=
    totallyBounded_of_finite_local_masses Subtype.val (fun _ : Fin 1 ↦ m) (fun _ ↦ weight)
      (fun _ ↦ hm) (fun u v ↦ by simpa [weight] using hDist u v)
  simpa only [Subtype.range_coe] using hTotal

end WP.V5.Task2.CriticalMoving.ActualOperator
