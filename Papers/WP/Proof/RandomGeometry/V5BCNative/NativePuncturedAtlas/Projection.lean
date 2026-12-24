import Papers.WP.Proof.RandomGeometry.V5BCNative.NativePuncturedAtlas.Atlas

/-! The SAME representative-preserving lift is analytic in both directions
for the actual native punctured atlas. No surface realization is chosen. -/
noncomputable section
open Set Complex Topology Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.NativePuncturedAtlas
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint

attribute [local instance] liftDiscrete liftFree
variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

@[simp] lemma native_chartAt_lift (p : SLQuotient Γ l) :
    letI := nativeChartedSpace Γ l
    chartAt ℂ (liftHomeomorph Γ l p)=nativeChart Γ l (chartAt ℂ p) := by
  let := nativeChartedSpace Γ l
  change nativeChart Γ l (chartAt ℂ ((liftHomeomorph Γ l).symm (liftHomeomorph Γ l p)))=_
  rw [Homeomorph.symm_apply_apply]

lemma nativeLift_complex_analytic :
    letI := nativeChartedSpace Γ l
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (liftHomeomorph Γ l) := by
  let := nativeChartedSpace Γ l
  let : IsManifold 𝓘(ℂ) ω (OrbitSurface Γ) := nativeAnalytic Γ l
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := liftHomeomorph Γ l p)
    (mem_chart_source ℂ (liftHomeomorph Γ l p))).mpr
  refine ⟨(liftHomeomorph Γ l).continuous.continuousAt, ?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe,Function.id_comp,native_chartAt_lift]
  have he : ((nativeChart Γ l (chartAt ℂ p) : OrbitSurface Γ → ℂ) ∘
      liftHomeomorph Γ l)=chartAt ℂ p := by
    funext q
    simp only [Function.comp_apply,nativeChart_apply,Homeomorph.symm_apply_apply]
  rw [he]
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

lemma nativeLift_inverse_complex_analytic :
    letI := nativeChartedSpace Γ l
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (liftHomeomorph Γ l).symm := by
  let := nativeChartedSpace Γ l
  let : IsManifold 𝓘(ℂ) ω (OrbitSurface Γ) := nativeAnalytic Γ l
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := (liftHomeomorph Γ l).symm p)
    (mem_chart_source ℂ ((liftHomeomorph Γ l).symm p))).mpr
  refine ⟨(liftHomeomorph Γ l).symm.continuous.continuousAt, ?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe,Function.id_comp]
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ p) p
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

lemma nativeLift_real_analytic :
    letI := nativeChartedSpace Γ l
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (liftHomeomorph Γ l) := by
  let := nativeChartedSpace Γ l
  let : IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Γ) := nativeRealAnalytic Γ l
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := liftHomeomorph Γ l p)
    (mem_chart_source ℂ (liftHomeomorph Γ l p))).mpr
  refine ⟨(liftHomeomorph Γ l).continuous.continuousAt, ?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe,Function.id_comp,native_chartAt_lift]
  have he : ((nativeChart Γ l (chartAt ℂ p) : OrbitSurface Γ → ℂ) ∘
      liftHomeomorph Γ l)=chartAt ℂ p := by
    funext q
    simp only [Function.comp_apply,nativeChart_apply,Homeomorph.symm_apply_apply]
  rw [he]
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

lemma nativeLift_inverse_real_analytic :
    letI := nativeChartedSpace Γ l
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (liftHomeomorph Γ l).symm := by
  let := nativeChartedSpace Γ l
  let : IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Γ) := nativeRealAnalytic Γ l
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := (liftHomeomorph Γ l).symm p)
    (mem_chart_source ℂ ((liftHomeomorph Γ l).symm p))).mpr
  refine ⟨(liftHomeomorph Γ l).symm.continuous.continuousAt, ?_⟩
  simp only [extChartAt,OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe,Function.id_comp]
  change ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ω (chartAt ℂ p) p
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

/-- Every original upper-half-plane point has the SAME native projected
point; the atlas does not assign a new point or an independent frame. -/
lemma native_projection_complex_analytic :
    letI := nativeChartedSpace Γ l
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (projection Γ) := by
  let := nativeChartedSpace Γ l
  let : IsManifold 𝓘(ℂ) ω (OrbitSurface Γ) := nativeAnalytic Γ l
  have h := (nativeLift_complex_analytic Γ l).comp
    (WP.Geometry.HyperbolicModel.OrbitSurface.analytic_projection l.group)
  exact h

end WP.V5.Brownian.BC.NativePuncturedAtlas
