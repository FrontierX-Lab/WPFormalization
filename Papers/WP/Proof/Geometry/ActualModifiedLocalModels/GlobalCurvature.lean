import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.FrameCurvature

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModifiedLocalModels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspRelative WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.ModifiedArea WP.V5.Spectral.RelativeCollar
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledCurvature
open WP.V5.Geometry.ConformalNormal Set Filter InnerProductSpace
open scoped UpperHalfPlane MatrixGroups _root_.Topology ContDiff

lemma coefficient_curvature_germ_congr (f g:ℂ→ℝ) (z:ℂ)
    (hf:ContDiffAt ℝ 2 f z) (hg:ContDiffAt ℝ 2 g z)
    (hf0:0<f z) (hg0:0<g z) (he:f=ᶠ[𝓝 z]g) :
    -euclideanLaplacian (fun q=>Real.log (f q)) z/(2*f z) =
      -euclideanLaplacian (fun q=>Real.log (g q)) z/(2*g z) := by
  have heLog : (fun q=>Real.log (f q))=ᶠ[𝓝 z](fun q=>Real.log (g q)) :=
    he.mono (fun _ h=>congrArg Real.log h)
  rw [euclideanLaplacian_eq _ _ (hf.log hf0.ne'),euclideanLaplacian_eq _ _ (hg.log hg0.ne'),
    (laplacian_congr_nhds heLog).self_of_nhds,he.self_of_nhds]

/-- ONE constant before ALL source groups, genus/cusp counts and surfaces.
The original complete cap/collar/off-support classification and actual
physical chart transports produce the bound at EVERY original chart
point; no curvature, coverage or geometry result is an input field. -/
theorem actual_original_curvature_uniform : ∃K:ℝ,0<K ∧
    ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀(p:FilledPoint C.lift.group)(z:ℂ),z∈(chartAt ℂ p).target→
      |-euclideanLaplacian (fun q=>Real.log (pointCoefficient C p q)) z/(2*pointCoefficient C p z)|≤K := by
  obtain ⟨Kc,hKc,hcap⟩ := actual_original_center_curvature_uniform
  obtain ⟨Kf,hKf,hframe⟩ := actual_frame_curvature_uniform
  refine ⟨max Kc Kf,lt_of_lt_of_le hKc (le_max_left _ _),?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  intro p z hz
  cases p with
  | inr c =>
    have hself : z∈((chartAt ℂ (newPoint C.lift.group c)).symm.trans
        (centerFilledChart C.lift.group c)).source :=
      ⟨hz,(centerFilledChart C.lift.group c).map_target hz⟩
    exact (hcap Gamma n C c (newPoint C.lift.group c) z hself).trans (le_max_left _ _)
  | inl p =>
    change z∈(oldFilledChart C.lift.group p).target at hz
    have hzt : z∈(chartAt ℂ p).target := by simpa only [oldFilledChart_target] using hz
    have him := oldChart_target_im C.lift.group p z hzt
    rcases actual_old_weight_local_models C p z hzt with hcapq|hcol|hold
    · obtain ⟨j,hj⟩ := hcapq
      have hov : z∈((chartAt ℂ (oldPoint C.lift.group p)).symm.trans
          (centerFilledChart C.lift.group (sourceCuspEquiv C j))).source := by
        change z∈(oldFilledChart C.lift.group p).target ∧
          (oldFilledChart C.lift.group p).symm z∈(centerFilledChart C.lift.group (sourceCuspEquiv C j)).source
        refine ⟨hz,?_⟩
        rw [oldFilledChart_symm_apply]
        exact hj
      exact (hcap Gamma n C (sourceCuspEquiv C j) (oldPoint C.lift.group p) z hov).trans (le_max_left _ _)
    · obtain ⟨c,hc,P,hN⟩ := hcol
      let ell := translationLength (classDeck C.lift.group c)
      have hell : 0<ell := translationLength_pos _ (classDeck_hyperbolic C.lift.group c)
      change oldWeight C=ᶠ[𝓝 z]frameWeight P ell at hN
      have hcurv := coefficient_curvature_germ_congr (oldWeight C) (frameWeight P ell) z
        ((oldWeight_smoothAt C z him).of_le (by simp))
        ((frameWeight_smoothAt P ell hell z him).of_le (by simp))
        (oldWeight_positive C z him) (frameWeight_positive P ell hell z him) hN
      change |-euclideanLaplacian (fun q=>Real.log (oldWeight C q)) z/(2*oldWeight C z)|≤_
      rw [hcurv]
      exact (hframe P ell hell z him).trans (le_max_right _ _)
    · have hId : (fun q:ℂ=>1/q.im^2)=frameWeight 1 (4*collarB) := by
        funext q
        exact (unchanged_frame_weight 1 q).symm
      rw [hId] at hold
      have hell : 0<4*collarB := by positivity [collarB_positive]
      have hcurv := coefficient_curvature_germ_congr (oldWeight C) (frameWeight 1 (4*collarB)) z
        ((oldWeight_smoothAt C z him).of_le (by simp))
        ((frameWeight_smoothAt 1 (4*collarB) hell z him).of_le (by simp))
        (oldWeight_positive C z him) (frameWeight_positive 1 (4*collarB) hell z him) hold
      change |-euclideanLaplacian (fun q=>Real.log (oldWeight C q)) z/(2*oldWeight C z)|≤_
      rw [hcurv]
      exact (hframe 1 (4*collarB) hell z him).trans (le_max_right _ _)

/-- The actual normal Gaussian-curvature FUNCTION has a source-uniform
bound. Both the function and the bound are derived from the SAME
previously constructed weight; the original filled carrier/atlas remain. -/
theorem actual_filled_gaussian_curvature_uniform : ∃K:ℝ,0<K ∧
    ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
      letI : DiscreteTopology C.lift.group := C.discrete
      letI : IsCancelSMul C.lift.group ℍ := C.free
      ∀p:FilledPoint C.lift.group,|gaussianCurvature (actualWeight C) p|≤K := by
  obtain ⟨K,hK,hbound⟩ := actual_original_curvature_uniform
  refine ⟨K,hK,?_⟩
  intro Gamma n C
  have : DiscreteTopology C.lift.group := C.discrete
  have : IsCancelSMul C.lift.group ℍ := C.free
  intro p
  let i := chartIndex (actualAtlas C) p
  exact hbound Gamma n C (chartBase C i) ((actualAtlas C).chart i p)
    (((actualAtlas C).chart i).map_source (chartIndex_mem (actualAtlas C) p))
end WP.V5.Spectral.ModifiedLocalModels
