import Papers.WP.Proof.Local.ConformalWitness.FilledComplex.AnalyticAtlas
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea

noncomputable section
open Set Complex Topology Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily

local instance nativeLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance nativeLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

instance nativeFilledT2 : T2Space (NativeFilledPoint Γ l) :=
  (filledLiftHomeomorph Γ l).t2Space

instance nativeFilledSecondCountable : SecondCountableTopology (NativeFilledPoint Γ l) := by
  let : SecondCountableTopology (FilledPoint l.group) := filled_secondCountable l.group
  exact (filledLiftHomeomorph Γ l).symm.secondCountableTopology

instance nativeFilledConnected : ConnectedSpace (NativeFilledPoint Γ l) :=
  (filledLiftHomeomorph Γ l).connectedSpace_iff.mp inferInstance

/-- The original representative-preserving homeomorphism transports actual
charts. The native point/area carrier is unchanged. -/
def nativeChart (e : OpenPartialHomeomorph (FilledPoint l.group) ℂ) :
    OpenPartialHomeomorph (NativeFilledPoint Γ l) ℂ :=
  (filledLiftHomeomorph Γ l).symm.transOpenPartialHomeomorph e

@[simp] theorem nativeChart_apply (e : OpenPartialHomeomorph (FilledPoint l.group) ℂ)
    (p : NativeFilledPoint Γ l) :
    nativeChart Γ l e p = e ((filledLiftHomeomorph Γ l).symm p) := rfl

@[simp] theorem nativeChart_symm_apply (e : OpenPartialHomeomorph (FilledPoint l.group) ℂ)
    (z : ℂ) : (nativeChart Γ l e).symm z = filledLiftHomeomorph Γ l (e.symm z) := rfl

@[simp] theorem nativeChart_source (e : OpenPartialHomeomorph (FilledPoint l.group) ℂ) :
    (nativeChart Γ l e).source = (filledLiftHomeomorph Γ l).symm ⁻¹' e.source := rfl

@[simp] theorem nativeChart_target (e : OpenPartialHomeomorph (FilledPoint l.group) ℂ) :
    (nativeChart Γ l e).target = e.target := rfl

instance nativeFilledChartedSpace : ChartedSpace ℂ (NativeFilledPoint Γ l) where
  atlas := nativeChart Γ l '' atlas ℂ (FilledPoint l.group)
  chartAt p := nativeChart Γ l (chartAt ℂ ((filledLiftHomeomorph Γ l).symm p))
  mem_chart_source p := mem_chart_source ℂ ((filledLiftHomeomorph Γ l).symm p)
  chart_mem_atlas p := ⟨_, chart_mem_atlas ℂ ((filledLiftHomeomorph Γ l).symm p), rfl⟩

theorem native_transition_source (e e' : OpenPartialHomeomorph (FilledPoint l.group) ℂ) :
    ((nativeChart Γ l e).symm.trans (nativeChart Γ l e')).source =
      (e.symm.trans e').source := by
  ext z
  change (z ∈ e.target ∧ (filledLiftHomeomorph Γ l).symm
    (filledLiftHomeomorph Γ l (e.symm z)) ∈ e'.source) ↔
      (z ∈ e.target ∧ e.symm z ∈ e'.source)
  rw [Homeomorph.symm_apply_apply]

theorem native_transition_function (e e' : OpenPartialHomeomorph (FilledPoint l.group) ℂ) :
    ((nativeChart Γ l e).symm.trans (nativeChart Γ l e') : ℂ → ℂ) =
      (e.symm.trans e' : ℂ → ℂ) := by
  funext z
  change e' ((filledLiftHomeomorph Γ l).symm
    (filledLiftHomeomorph Γ l (e.symm z))) = e' (e.symm z)
  rw [Homeomorph.symm_apply_apply]

/-- A genuine Riemann surface on the SAME original PSL quotient plus its
actual cusp centers, for ANY supplied coherent lift, with no finite-area hypothesis. -/
instance nativeFilledAnalytic : IsManifold 𝓘(ℂ) ω (NativeFilledPoint Γ l) := by
  apply isManifold_of_contDiffOn 𝓘(ℂ) ω (NativeFilledPoint Γ l)
  intro f f' hf hf'
  change f ∈ nativeChart Γ l '' atlas ℂ (FilledPoint l.group) at hf
  change f' ∈ nativeChart Γ l '' atlas ℂ (FilledPoint l.group) at hf'
  obtain ⟨e, he, rfl⟩ := hf
  obtain ⟨e', he', rfl⟩ := hf'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, Set.range_id, inter_univ,
    native_transition_source, native_transition_function]
  exact filled_transition l.group e e' he he'

@[simp] theorem native_chartAt_lift (p : FilledPoint l.group) :
    chartAt ℂ (filledLiftHomeomorph Γ l p) = nativeChart Γ l (chartAt ℂ p) := by
  change nativeChart Γ l (chartAt ℂ ((filledLiftHomeomorph Γ l).symm
    (filledLiftHomeomorph Γ l p))) = _
  rw [Homeomorph.symm_apply_apply]

/-- The SAME point homeomorphism is biholomorphic for the proved atlases. -/
theorem filledLift_analytic :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (filledLiftHomeomorph Γ l) := by
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := filledLiftHomeomorph Γ l p)
    (mem_chart_source ℂ (filledLiftHomeomorph Γ l p))).mpr
  refine ⟨(filledLiftHomeomorph Γ l).continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, Function.id_comp, native_chartAt_lift]
  have he : ((nativeChart Γ l (chartAt ℂ p) : NativeFilledPoint Γ l → ℂ) ∘
      filledLiftHomeomorph Γ l) = chartAt ℂ p := by
    funext q
    simp only [Function.comp_apply, nativeChart_apply, Homeomorph.symm_apply_apply]
  rw [he]
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

theorem filledLift_inverse_analytic :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (filledLiftHomeomorph Γ l).symm := by
  intro p
  apply (contMDiffAt_iff_target_of_mem_source
    (y := (filledLiftHomeomorph Γ l).symm p)
    (mem_chart_source ℂ ((filledLiftHomeomorph Γ l).symm p))).mpr
  refine ⟨(filledLiftHomeomorph Γ l).symm.continuous.continuousAt, ?_⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe,
    modelWithCornersSelf_coe, Function.id_comp]
  change ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ p) p
  exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) (mem_chart_source ℂ p)

/-- The original native projection, followed by the literal old-point
inclusion, is holomorphic on the original upper half-plane. -/
theorem native_projection_analytic : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω
    (nativeOldPoint Γ l ∘ WP.V5.Local.Representation.projection Γ) := by
  have he : nativeOldPoint Γ l ∘ WP.V5.Local.Representation.projection Γ =
      filledLiftHomeomorph Γ l ∘ oldPoint l.group ∘
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group := by
    funext z
    exact (filledLift_original_projection Γ l z).symm
  rw [he]
  exact (filledLift_analytic Γ l).comp ((oldPoint_analytic l.group).comp
    (WP.Geometry.HyperbolicModel.OrbitSurface.analytic_projection l.group))

/-- WHOLE old-coordinate graph: every original native point is read by the
same actual SL quotient coordinate, not a separately chosen surface chart. -/
theorem native_old_coordinate (p x : WP.Geometry.HyperbolicModel.OrbitSurface l.group) :
    nativeChart Γ l (oldFilledChart l.group p)
      (nativeOldPoint Γ l (WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l x)) =
      chartAt ℂ p x := by
  have hp : nativeOldPoint Γ l (WP.V5.Task2.CriticalMoving.Joint.liftForward Γ l x) =
      filledLiftHomeomorph Γ l (oldPoint l.group x) := rfl
  rw [hp, nativeChart_apply, Homeomorph.symm_apply_apply, oldFilledChart_oldPoint]

/-- WHOLE filled cusp-disk graph, INCLUDING its added center. -/
theorem native_center_coordinate (c : ParabolicCuspClass l.group) (v : FillDisk) :
    nativeChart Γ l (centerFilledChart l.group c)
      (filledLiftHomeomorph Γ l (centerChart l.group c v)) = v.val := by
  rw [nativeChart_apply, Homeomorph.symm_apply_apply, centerFilledChart_on_disk]

end WP.V5.Local.ConformalWitness.FilledComplex
