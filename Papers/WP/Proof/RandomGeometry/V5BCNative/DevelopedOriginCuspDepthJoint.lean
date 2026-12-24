import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginDepthJoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereAreaTimeSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualProjection
import Papers.WP.Proof.Geometry.ActualUnitCuspProjectionDepthBorel

/-! Both depth controls in the original area-to-leaf estimate concern
the same sample. The cusp term uses the existing physical projection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory Filter ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev originLiftGroup (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :=
  (F.realize t).cusps.lift.group

local instance originLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (originLiftGroup F t) := (F.realize t).cusps.discrete

local instance originLiftFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (originLiftGroup F t) ℍ := (F.realize t).cusps.free

private theorem originLiftArea_ne_top (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    WP.Geometry.HyperbolicModel.OrbitSurface.area (originLiftGroup F t) univ ≠ ⊤ := by
  let Λ := finiteCofiniteGroup F t
  have hMP := WP.V5.Stage1.NativeQuotient.liftForward_measurePreserving Λ.val (F.realize t).cusps.lift
  have h := hMP.measure_preimage (s := univ) MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ] at h
  exact h.symm ▸ Λ.property.2

local instance originLiftFiniteCusps (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (originLiftGroup F t)) := by
  let : Finite (ParabolicCuspClass (originLiftGroup F t)) :=
    finite_parabolicCuspClass _ (originLiftArea_ne_top F t)
  exact Fintype.ofFinite _

/-- The physical distance to the original unit-cusp clipping on the same
complete old quotient. It is zero outside the open unit cusp tails. -/
def finiteOriginUnitCuspDepth (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (z : ℍ) : ℝ :=
  let Γ := originLiftGroup F t
  let q := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z
  dist q (WP.V5.Brownian.originalSphereUnitCuspProjection Γ q)

theorem finiteOrigin_unit_cusp_depth_nonneg (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z : ℍ) : 0 ≤ finiteOriginUnitCuspDepth F t z :=
  dist_nonneg

/-- On the same physical quotient, the clipping displacement is exactly
the distance to the closed unit-cusp core. -/
theorem finiteOrigin_unit_cusp_depth_eq_infDist (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z : ℍ) :
    let Γ := originLiftGroup F t
    let T := WP.V5.Brownian.originalSphereUnitCuspProjection Γ
    finiteOriginUnitCuspDepth F t z =
      Metric.infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ z) (range T) := by
  let Γ := originLiftGroup F t
  obtain ⟨_,_,_,_,_,_,hNear,_,_,_⟩ :=
    (actual_complete_unit_cusp_framed_displacement_tail Γ).choose_spec.choose_spec.choose_spec
  exact (hNear _).symm

/-- The clipping depth is one-Lipschitz on the actual quotient. -/
theorem finiteOrigin_unit_cusp_depth_le_add_projection_dist (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z w : ℍ) :
    let Γ := originLiftGroup F t
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
    finiteOriginUnitCuspDepth F t w ≤ finiteOriginUnitCuspDepth F t z + dist (π z) (π w) := by
  intro Γ π
  let T := WP.V5.Brownian.originalSphereUnitCuspProjection Γ
  rw [finiteOrigin_unit_cusp_depth_eq_infDist F t w]
  calc
    Metric.infDist (π w) (range T) ≤ dist (π w) (T (π z)) :=
      Metric.infDist_le_dist_of_mem (mem_range_self (π z))
    _ ≤ dist (π w) (π z) + dist (π z) (T (π z)) := dist_triangle _ _ _
    _ = finiteOriginUnitCuspDepth F t z + dist (π z) (π w) := by
      rw [dist_comm (π w) (π z),add_comm]
      rfl

/-- The same depth estimate in any original covering chart. -/
theorem finiteOrigin_unit_cusp_depth_le_add_dist (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z w : ℍ) :
    finiteOriginUnitCuspDepth F t w ≤ finiteOriginUnitCuspDepth F t z + dist z w :=
  (finiteOrigin_unit_cusp_depth_le_add_projection_dist F t z w).trans
    (add_le_add le_rfl (WP.Geometry.HyperbolicModel.OrbitSurface.dist_projection_le (originLiftGroup F t) z w))

/-- The physical depth depends only on the point of the actual surface. -/
theorem finiteOrigin_unit_cusp_depth_eq_of_projection_eq
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (z w : ℍ) :
    let Γ := originLiftGroup F t
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
    π z = π w → finiteOriginUnitCuspDepth F t z = finiteOriginUnitCuspDepth F t w := by
  intro Γ π h
  let T := WP.V5.Brownian.originalSphereUnitCuspProjection Γ
  exact congrArg (fun q => dist q (T q)) h

/-- The origin height coordinate of every point in the actual retained
unit-cusp core is at most one in the same finite one-period development. -/
theorem finiteOrigin_core_developed_height_le_one (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (z : ℍ) (hz : finiteOriginUnitCuspDepth F t z = 0) :
    (((finiteOriginUnitFrame t (F.realize t))⁻¹) • finiteOriginLift F (t,z)).im ≤ 1 := by
  let R := F.realize t
  let Δ := originLiftGroup F t
  let P := finiteOriginUnitFrame t R
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ
  let T := WP.V5.Brownian.originalSphereUnitCuspProjection Δ
  let w := P⁻¹ • finiteOriginLift F (t,z)
  have hZero : dist (π z) (T (π z)) = 0 := hz
  have hZ : π z ∈ range T := ⟨π z,(dist_eq_zero.mp hZero).symm⟩
  have hLift : π (finiteOriginLift F (t,z)) = π z :=
    (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective (finiteCofiniteGroup F t).val
      R.cusps.lift).injective (projection_finiteOriginLift F (t,z))
  have hW : P • w = finiteOriginLift F (t,z) := smul_inv_smul P _
  have hwMem : π (P • w) ∈ range T := by rwa [hW,hLift]
  obtain ⟨g,hg,hForm⟩ := finiteOriginUnitFrame_primitive t R
  let a : primitiveParabolics Δ := ⟨g,hg⟩
  have hOutside :=
    WP.V5.Brownian.original_sphere_unit_cusp_projection_range_subset_outside Δ P a hForm hwMem
  change π (P • w) ∉ π '' ((fun p : ℍ => P • p) '' horoballStrip 1 1) at hOutside
  rw [actual_unit_cusp_period_image Δ P g hForm] at hOutside
  by_contra! hHigh
  exact hOutside ⟨P • w,⟨w,hHigh,rfl⟩,rfl⟩

/-- For the original area sample, the depth of its actual vertical red
foot is bounded by the two existing exponential displacements on that
same sample. The red foot is returned in the actual unframed quotient. -/
theorem finiteOrigin_unit_cusp_depth_at_vertical_red_foot
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    ∀ᵐ z ∂fullAreaUpstairsKernel (finiteCofiniteGroup F t),
      let w := P⁻¹ • finiteOriginLift F (t,z)
      ∃ b : ℍ, b.re = w.re ∧ b.im = originRedHeight R.cusps.lift.group P w.re ∧
        finiteOriginVerticalDepth F t z = dist w b ∧
        finiteOriginUnitCuspDepth F t (P • b) ≤
          finiteOriginUnitCuspDepth F t z + finiteOriginVerticalDepth F t z := by
  intro R P
  refine (finiteOrigin_actual_fullArea_vertical_depth_law F t).2.1.mono ?_
  intro z hz
  let w : ℍ := P⁻¹ • finiteOriginLift F (t,z)
  obtain ⟨b,hRe,hIm,hVertical⟩ := hz
  refine ⟨b,hRe,hIm,hVertical,?_⟩
  let Γ := (finiteCofiniteGroup F t).val
  let l := R.cusps.lift
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  have hLift : π (finiteOriginLift F (t,z)) = π z :=
    (WP.V5.Task2.CriticalMoving.Joint.liftForward_bijective Γ l).injective
      (projection_finiteOriginLift F (t,z))
  have hDepth := finiteOrigin_unit_cusp_depth_eq_of_projection_eq F t
    (finiteOriginLift F (t,z)) z hLift
  have hW : P • w = finiteOriginLift F (t,z) := smul_inv_smul P _
  have hDist : dist (finiteOriginLift F (t,z)) (P • b) = dist w b := by
    rw [←hW]
    exact (isometry_smul ℍ P).dist_eq _ _
  have h := finiteOrigin_unit_cusp_depth_le_add_dist F t (finiteOriginLift F (t,z)) (P • b)
  rwa [hDepth,hDist,←hVertical] at h

/-- This second depth is jointly measurable on the same finite code and
physical point. The existing short-parabolic test supplies every level. -/
theorem measurable_finiteOriginUnitCuspDepth_joint (F : ClassicalFiniteGeometrySource) :
    Measurable (fun x : StrictFiniteTree 0 × ℍ => finiteOriginUnitCuspDepth F x.1 x.2) := by
  let G (t : StrictFiniteTree 0) := (finiteCofiniteGroup F t).val
  let l (t : StrictFiniteTree 0) := (F.realize t).cusps.lift
  let H (t : StrictFiniteTree 0) := actual_complete_unit_cusp_framed_displacement_tail (originLiftGroup F t)
  let g (t : StrictFiniteTree 0) := (H t).choose
  let P (t : StrictFiniteTree 0) := (H t).choose_spec.choose
  let T (t : StrictFiniteTree 0) := WP.V5.Brownian.originalSphereUnitCuspProjection (originLiftGroup F t)
  have h (t : StrictFiniteTree 0) := (H t).choose_spec.choose_spec.choose_spec
  exact measurable_actual_unit_cusp_projection_depth G
    (measurable_subtype_coe.comp (measurable_finiteCofiniteGroup F)) l g P T
    (fun t => (h t).1) (fun t => (h t).2.1) (fun t => (h t).2.2.2.1)
    (fun t => (h t).2.2.2.2.1) (fun t => (h t).2.2.2.2.2.1)

/-- The actual physical cusp-depth tail is bounded by the same
exponential under the existing upstairs area marginal. -/
theorem finiteOrigin_actual_fullArea_unit_cusp_depth_tail
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (d : ℝ) (hd : 0 ≤ d) :
    fullAreaUpstairsKernel (finiteCofiniteGroup F t) {z | d < finiteOriginUnitCuspDepth F t z} ≤
      ENNReal.ofReal (Real.exp (-d)) := by
  let Λ := finiteCofiniteGroup F t
  let l := (F.realize t).cusps.lift
  let Γ := originLiftGroup F t
  let : DiscreteTopology l.group := originLiftDiscrete F t
  let : IsCancelSMul l.group ℍ := originLiftFree F t
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection Γ
  let T := WP.V5.Brownian.originalSphereUnitCuspProjection Γ
  let A := {q | d < dist q (T q)}
  obtain ⟨hMeas,hTail⟩ := WP.V5.Brownian.original_sphere_cusp_projection_depth Γ (originLiftArea_ne_top F t)
  have hA : MeasurableSet A := measurableSet_lt measurable_const (measurable_id.dist hMeas)
  change (fullAreaUpstairsKernel Λ) (π ⁻¹' A) ≤ _
  rw [←Measure.map_apply (WP.Geometry.HyperbolicModel.OrbitSurface.measurable_projection Γ) hA,
    WP.V5.Brownian.fullAreaUpstairsKernel_map_lift_projection Λ l]
  exact hTail d hd

/-- The original cusp-depth control holds in the same joint law as the
vertical-depth control and retains the untrimmed WP area marginal. -/
theorem finiteOrigin_actual_fullAreaLeafTime_unit_cusp_depth_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ClassicalFiniteGeometrySource) (tree : Ω → StrictFiniteTree 0)
    (hTree : Measurable tree) {n : ℕ}
    (times : Ω → Fin (n+1) → I) (hTimes : ∀ i, Measurable (fun ω => times ω i))
    (contourTime : Ω × ℍ → I) (hContour : Measurable contourTime) :
    let Γ := finiteCofiniteGroup F ∘ tree
    let hΓ := (measurable_finiteCofiniteGroup F).comp hTree
    let ρ := WP.V5.Brownian.fullAreaLeafTimeKernel Γ hΓ times contourTime
    ∀ d ≥ 0, (P ⊗ₘ ρ) {w | d < finiteOriginUnitCuspDepth F (tree w.1) w.2.2} ≤
      ENNReal.ofReal (Real.exp (-d)) := by
  intro Γ hΓ ρ d hd
  let f (q : Ω × ℍ) : StrictFiniteTree 0 × ℍ := (tree q.1,q.2)
  let W := (fun q : StrictFiniteTree 0 × ℍ => finiteOriginUnitCuspDepth F q.1 q.2) ∘ f
  have hf : Measurable f := ((hTree.comp measurable_fst :
    Measurable (fun q : Ω × ℍ => tree q.1))).prodMk measurable_snd
  have hW : Measurable W := (measurable_finiteOriginUnitCuspDepth_joint F).comp hf
  change (P ⊗ₘ ρ) {w | d < W (w.1,w.2.2)} ≤ _
  have hE := fullAreaLeafTime_joint_area_superlevel P Γ hΓ times hTimes contourTime hContour
    W hW d
  calc
    _ = ∫⁻ ω, (fullAreaUpstairsKernel (Γ ω)) {z | d < W (ω,z)} ∂P := hE
    _ ≤ ∫⁻ _ : Ω, ENNReal.ofReal (Real.exp (-d)) ∂P := by
      apply lintegral_mono
      intro ω
      change (fullAreaUpstairsKernel (finiteCofiniteGroup F (tree ω)))
        {z : ℍ | d < finiteOriginUnitCuspDepth F (tree ω) z} ≤ _
      exact finiteOrigin_actual_fullArea_unit_cusp_depth_tail F (tree ω) d hd
    _ = _ := by rw [lintegral_const,measure_univ,mul_one]

/-- Both source depth laws in the original annealed estimate now follow
on the actual area and leaf-time kernel. The remaining geometric input
is the distance comparison on its stated high-probability event. -/
theorem actual_leafTime_annealed_distance_with_original_depths
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (times : ∀ n, Ω n → Fin (n+1) → I) (hTimes : ∀ n i, Measurable (fun ω => times n ω i))
    (contourTime : ∀ n, Ω n × ℍ → I) (hContour : ∀ n, Measurable (contourTime n))
    (leafRepresentative : ∀ n, Ω n → I → ℍ)
    (good : ∀ n, Set (Ω n × (I × ℍ))) :
    let Γ n := finiteCofiniteGroup F ∘ tree n
    let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let ρ n := WP.V5.Brownian.fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let μ n := P n ⊗ₘ ρ n
    let D (n : ℕ) (w : Ω n × (I × ℍ)) := orbitDistance (Γ n w.1).val w.2.2
      (leafRepresentative n w.1 w.2.1)
    let V (n : ℕ) (w : Ω n × (I × ℍ)) := finiteOriginVerticalDepth F (tree n w.1) w.2.2
    let W (n : ℕ) (w : Ω n × (I × ℍ)) := finiteOriginUnitCuspDepth F (tree n w.1) w.2.2
    Tendsto (fun n => μ n (good n)ᶜ) atTop (𝓝 0) →
    (∀ n w, w ∈ good n → D n w ≤ V n w + W n w + 18 * (Real.log ((n:ℝ)+1))^2) →
    ∀ ε > (0:ℝ), Tendsto (fun n => μ n {w | ε < (((n+1:ℕ):ℝ)) ^ (-(1/4):ℝ) * D n w}) atTop (𝓝 0) := by
  intro Γ hΓ ρ μ D V W hGood hD
  exact actual_leafTime_annealed_distance_with_original_area_depth P F tree hTree times hTimes
    contourTime hContour leafRepresentative W good hGood
    (fun n d hd => finiteOrigin_actual_fullAreaLeafTime_unit_cusp_depth_tail (P n) F (tree n)
      (hTree n) (times n) (hTimes n) (contourTime n) (hContour n) d hd)
    hD

end WP.V5.Brownian.BC
