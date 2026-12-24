import Math.Geometry.HyperbolicModel
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Analytic structure on the actual upper-half-plane orbit surface

For a discrete subgroup acting freely, the existing quotient charted-space
structure is a complex analytic manifold. No alternative atlas is installed.
The orbit projection is analytic, and each of its chosen local inverses is
analytic on its source.

The key local identity is that a covering local inverse composed with the
projection agrees near each point with a fixed Möbius transformation. Existing
upper-half-plane charts then identify quotient chart changes with analytic maps.
The carrier and topology are the same `OrbitSurface` used by the descended
metric and area modules; finite area, finite topological type and comparison
with every PSL₂ presentation are separate obligations.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff
open Topology Filter Set IsManifold ChartedSpace

namespace WP.Geometry.HyperbolicModel.OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

/-- The actual subgroup action is complex analytic in the standard charts. -/
theorem analytic_action (γ : Γ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun z : ℍ => γ • z) :=
  UpperHalfPlane.contMDiff_smul
    (g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) (by simp)

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- A covering local inverse, using the same choice as the existing atlas. -/
def localInverse (a : ℍ) : OpenPartialHomeomorph (OrbitSurface Γ) ℍ :=
  (projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt a

@[simp] theorem localInverse_symm (a : ℍ) : (localInverse Γ a).symm = projection Γ :=
  (projection_isCoveringMap Γ).isLocalHomeomorph.localInverseAt_symm a

/-- A local lift of the projection has a fixed Möbius germ. -/
theorem analyticAt_localInverse_projection (a z : ℍ)
    (hz : projection Γ z ∈ (localInverse Γ a).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (localInverse Γ a ∘ projection Γ) z := by
  let l := localInverse Γ a
  have hp : projection Γ (l (projection Γ z)) = projection Γ z := by
    have h := l.left_inv hz
    simpa only [l, localInverse_symm] using h
  obtain ⟨γ, hγ⟩ := (projection_eq_iff Γ z (l (projection Γ z))).mp hp.symm
  have hγz : γ • z ∈ l.target := by
    rw [hγ]
    exact l.map_source hz
  have hevent : ∀ᶠ w in 𝓝 z, γ • w ∈ l.target :=
    (continuous_const_smul γ).continuousAt (l.open_target.mem_nhds hγz)
  apply (analytic_action Γ γ z).congr_of_eventuallyEq
  filter_upwards [hevent] with w hw
  have h := l.right_inv hw
  simpa only [l, localInverse_symm, projection_smul, Function.comp_apply] using h

/-- The representative choice used by Mathlib's pushed-forward charted space. -/
def representative : OrbitSurface Γ → ℍ :=
  (projection_surjective Γ).hasRightInverse.choose

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem representative_rightInverse : Function.RightInverse (representative Γ) (projection Γ) :=
  (projection_surjective Γ).hasRightInverse.choose_spec

/-- Definitional identification with the original quotient charts. -/
theorem chartAt_eq_localInverse (q : OrbitSurface Γ) :
    chartAt ℂ q = (localInverse Γ (representative Γ q)).trans
      (chartAt ℂ (representative Γ q)) := rfl

theorem mem_atlas_iff_localInverse (e : OpenPartialHomeomorph (OrbitSurface Γ) ℂ) :
    e ∈ atlas ℂ (OrbitSurface Γ) ↔ ∃ q : OrbitSurface Γ,
      (localInverse Γ (representative Γ q)).trans (chartAt ℂ (representative Γ q)) = e :=
  Iff.rfl

/-- An upstairs chart read through a covering local inverse. -/
def liftedChart (a : ℍ) : OpenPartialHomeomorph (OrbitSurface Γ) ℂ :=
  (localInverse Γ a).trans (chartAt ℂ a)

/-- The transition between any two such lifted charts is complex analytic. -/
theorem analytic_liftedChart_transition (a b : ℍ) :
    ContDiffOn ℂ ω ((liftedChart Γ a).symm.trans (liftedChart Γ b))
      ((liftedChart Γ a).symm.trans (liftedChart Γ b)).source := by
  intro z hz
  have hz' := hz
  simp only [liftedChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.coe_trans_symm, localInverse_symm, Set.mem_inter_iff,
    Set.mem_preimage, Function.comp_apply] at hz'
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ a).symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hz'.1.1
  have hl := analyticAt_localInverse_projection Γ b ((chartAt ℂ a).symm z) hz'.2.1
  have hb : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ b)
      ((localInverse Γ b) (projection Γ ((chartAt ℂ a).symm z))) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hz'.2.2
  have hc := ((hb.comp (f := localInverse Γ b ∘ projection Γ) _ hl).comp z ha).contDiffAt
  simpa only [liftedChart, OpenPartialHomeomorph.coe_trans,
    OpenPartialHomeomorph.coe_trans_symm, localInverse_symm, Function.comp_def] using
    hc.contDiffWithinAt (s := ((liftedChart Γ a).symm.trans (liftedChart Γ b)).source)

/-- Analytic compatibility of the existing atlas; no charted-space replacement. -/
instance instIsManifoldComplexModelWithCornersSelfTopWithTopENat : IsManifold 𝓘(ℂ) ω (OrbitSurface Γ) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := (mem_atlas_iff_localInverse Γ e).mp he
  obtain ⟨q', rfl⟩ := (mem_atlas_iff_localInverse Γ e').mp he'
  simpa only [mfld_simps, liftedChart] using
    analytic_liftedChart_transition Γ (representative Γ q) (representative Γ q')

/-- The same charts also define a real analytic two-dimensional manifold. -/
instance instIsManifoldRealComplexModelWithCornersSelfTopWithTopENat : IsManifold 𝓘(ℝ, ℂ) ω (OrbitSurface Γ) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := (mem_atlas_iff_localInverse Γ e).mp he
  obtain ⟨q', rfl⟩ := (mem_atlas_iff_localInverse Γ e').mp he'
  simpa only [mfld_simps, liftedChart] using
    (analytic_liftedChart_transition Γ (representative Γ q)
      (representative Γ q')).restrict_scalars ℝ

/-- The actual orbit projection is complex analytic. -/
theorem analytic_projection : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (projection Γ) := by
  intro z
  apply contMDiffAt_iff_target.mpr
  refine ⟨(continuous_projection Γ).continuousAt, ?_⟩
  let a := representative Γ (projection Γ z)
  have hm : projection Γ z ∈ (localInverse Γ a).source ∧
      localInverse Γ a (projection Γ z) ∈ (chartAt ℂ a).source := by
    simpa only [chartAt_eq_localInverse, OpenPartialHomeomorph.trans_source,
      Set.mem_inter_iff, Set.mem_preimage] using mem_chart_source ℂ (projection Γ z)
  have hl := analyticAt_localInverse_projection Γ a z hm.1
  have ha : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ a)
      (localInverse Γ a (projection Γ z)) :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) hm.2
  have hc := ha.comp (f := localInverse Γ a ∘ projection Γ) z hl
  simpa only [extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
    chartAt_eq_localInverse, OpenPartialHomeomorph.coe_trans, Function.comp_assoc, a] using hc

/-- Every covering local inverse is analytic at each point of its source. -/
theorem analyticAt_localInverse (a : ℍ) {q : OrbitSurface Γ}
    (hq : q ∈ (localInverse Γ a).source) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (localInverse Γ a) q := by
  let b := representative Γ q
  let ζ := chartAt ℂ q q
  have ht : ζ ∈ ((localInverse Γ b).trans (chartAt ℂ b)).target := by
    simpa only [ζ, b, chartAt_eq_localInverse] using mem_chart_target ℂ q
  have hζ : ζ ∈ (chartAt ℂ b).target := ht.1
  have hp : projection Γ ((chartAt ℂ b).symm ζ) = q := by
    have h : (chartAt ℂ q).symm ζ = q :=
      (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
    simpa only [chartAt_eq_localInverse, OpenPartialHomeomorph.coe_trans_symm,
      localInverse_symm, Function.comp_apply] using h
  have hb : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ b).symm ζ :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hζ
  have hl := analyticAt_localInverse_projection Γ a ((chartAt ℂ b).symm ζ)
    (by rw [hp]; exact hq)
  have hc := hl.comp ζ hb
  apply contMDiffAt_iff_source.mpr
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      (localInverse Γ a ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) := by
    simpa only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
      chartAt_eq_localInverse, OpenPartialHomeomorph.coe_trans_symm,
      OpenPartialHomeomorph.coe_trans, localInverse_symm, Function.comp_def,
      Function.id_def, b, ζ] using hc
  exact hd.contMDiffWithinAt

/-- The projection's local inverses are analytic on their full open sources. -/
theorem analyticOn_localInverse (a : ℍ) :
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω (localInverse Γ a) (localInverse Γ a).source :=
  fun _ hq => (analyticAt_localInverse Γ a hq).contMDiffWithinAt

end WP.Geometry.HyperbolicModel.OrbitSurface
