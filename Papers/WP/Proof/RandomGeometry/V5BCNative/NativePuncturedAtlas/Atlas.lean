import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicSmooth

/-! The ORIGINAL punctured native PSL quotient, with actual old SL quotient
charts transported by the given representative-preserving coherent lift.
No filling, alternative carrier, chosen source realization or law is added. -/
noncomputable section
open Set Complex Topology Filter IsManifold
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff
namespace WP.V5.Brownian.BC.NativePuncturedAtlas
open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Task2.CriticalMoving.Joint

local instance liftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance liftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))

def nativeChart (e : OpenPartialHomeomorph (SLQuotient Γ l) ℂ) :
    OpenPartialHomeomorph (OrbitSurface Γ) ℂ :=
  (liftHomeomorph Γ l).symm.transOpenPartialHomeomorph e

@[simp] lemma nativeChart_apply (e : OpenPartialHomeomorph (SLQuotient Γ l) ℂ)
    (p : OrbitSurface Γ) : nativeChart Γ l e p=e ((liftHomeomorph Γ l).symm p) := rfl

@[simp] lemma nativeChart_symm_apply (e : OpenPartialHomeomorph (SLQuotient Γ l) ℂ)
    (z : ℂ) : (nativeChart Γ l e).symm z=liftHomeomorph Γ l (e.symm z) := rfl

@[simp] lemma nativeChart_source (e : OpenPartialHomeomorph (SLQuotient Γ l) ℂ) :
    (nativeChart Γ l e).source=(liftHomeomorph Γ l).symm ⁻¹' e.source := rfl

@[simp] lemma nativeChart_target (e : OpenPartialHomeomorph (SLQuotient Γ l) ℂ) :
    (nativeChart Γ l e).target=e.target := rfl

/-- Explicit supplied-l atlas; no classically selected lift is hidden in DATA. -/
@[instance_reducible]
def nativeChartedSpace : ChartedSpace ℂ (OrbitSurface Γ) where
  atlas := nativeChart Γ l '' atlas ℂ (SLQuotient Γ l)
  chartAt p := nativeChart Γ l (chartAt ℂ ((liftHomeomorph Γ l).symm p))
  mem_chart_source p := mem_chart_source ℂ ((liftHomeomorph Γ l).symm p)
  chart_mem_atlas p := ⟨_,chart_mem_atlas ℂ ((liftHomeomorph Γ l).symm p),rfl⟩

lemma native_transition_source (e e' : OpenPartialHomeomorph (SLQuotient Γ l) ℂ) :
    ((nativeChart Γ l e).symm.trans (nativeChart Γ l e')).source=(e.symm.trans e').source := by
  ext z
  change (z∈e.target ∧ (liftHomeomorph Γ l).symm (liftHomeomorph Γ l (e.symm z))∈e'.source) ↔
    (z∈e.target ∧ e.symm z∈e'.source)
  rw [Homeomorph.symm_apply_apply]

lemma native_transition_function (e e' : OpenPartialHomeomorph (SLQuotient Γ l) ℂ) :
    ((nativeChart Γ l e).symm.trans (nativeChart Γ l e') : ℂ → ℂ)=(e.symm.trans e' : ℂ → ℂ) := by
  funext z
  change e' ((liftHomeomorph Γ l).symm (liftHomeomorph Γ l (e.symm z)))=e' (e.symm z)
  rw [Homeomorph.symm_apply_apply]

lemma old_transition (e e' : OpenPartialHomeomorph (SLQuotient Γ l) ℂ)
    (he : e∈atlas ℂ (SLQuotient Γ l)) (he' : e'∈atlas ℂ (SLQuotient Γ l)) :
    ContDiffOn ℂ ω (e.symm.trans e') (e.symm.trans e').source := by
  intro z hz
  have hf := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (subset_maximalAtlas he) hz.1
  have hg := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω)
    (subset_maximalAtlas he') hz.2
  exact (hg.comp z hf).contDiffAt.contDiffWithinAt

lemma nativeAnalytic :
    let := nativeChartedSpace Γ l
    IsManifold 𝓘(ℂ) ω (OrbitSurface Γ) := by
  let := nativeChartedSpace Γ l
  apply isManifold_of_contDiffOn 𝓘(ℂ) ω (OrbitSurface Γ)
  intro f f' hf hf'
  change f∈nativeChart Γ l '' atlas ℂ (SLQuotient Γ l) at hf
  change f'∈nativeChart Γ l '' atlas ℂ (SLQuotient Γ l) at hf'
  obtain ⟨e,he,rfl⟩ := hf
  obtain ⟨e',he',rfl⟩ := hf'
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,Set.range_id,inter_univ,
    native_transition_source,native_transition_function]
  exact old_transition Γ l e e' he he'

lemma nativeRealAnalytic :
    let := nativeChartedSpace Γ l
    IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Γ) := by
  let := nativeChartedSpace Γ l
  apply isManifold_of_contDiffOn 𝓘(ℝ, ℂ) ω (OrbitSurface Γ)
  intro f f' hf hf'
  change f∈nativeChart Γ l '' atlas ℂ (SLQuotient Γ l) at hf
  change f'∈nativeChart Γ l '' atlas ℂ (SLQuotient Γ l) at hf'
  obtain ⟨e,he,rfl⟩ := hf
  obtain ⟨e',he',rfl⟩ := hf'
  simp only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,preimage_id_eq,Set.range_id,inter_univ,
    native_transition_source,native_transition_function]
  exact (old_transition Γ l e e' he he').restrict_scalars ℝ

end WP.V5.Brownian.BC.NativePuncturedAtlas
