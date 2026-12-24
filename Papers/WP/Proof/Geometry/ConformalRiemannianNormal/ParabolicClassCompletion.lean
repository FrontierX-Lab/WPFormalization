import Papers.WP.Proof.Geometry.ConformalRiemannianNormal.NPSTarget
import Papers.WP.Proof.Local.DoublyPointedSurface.Countability
import Vendor.Luzin.AnalyticNullMeasurable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! Descriptive-set reduction on the actual measured isometry quotient.
The model coding obligation is analyticity of the literal parabolic event
in the Polish completion. A Borel coding of actual models suffices. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory TopologicalSpace

namespace WP.V5.Geometry.ConformalNormal
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.CompactGlobal

local instance : MetricSpace ProperGHP := properClassMetric
local instance : SecondCountableTopology ProperGHP := WP.V5.Local.DoubleSurface.properGHP_secondCountable
local instance : SeparableSpace ProperGHP := inferInstance

/-- The exact proper measured GHP carrier embedded in its metric completion. -/
abbrev ProperGHPCompletion := UniformSpace.Completion ProperGHP

local instance : MeasurableSpace ProperGHPCompletion := borel _
local instance : BorelSpace ProperGHPCompletion := ⟨rfl⟩

/-- The good event on the original proper measured class space. -/
def parabolicClassSet : Set ProperGHP := {c | ParabolicClass c}

/-- The same good event viewed inside the complete separable metric space. -/
def completedParabolicClassSet : Set ProperGHPCompletion :=
  (fun c : ProperGHP => (c : ProperGHPCompletion)) '' parabolicClassSet

/-- A Borel metric-area class map on a standard Borel parameter set
gives an analytic image in the completion. The proof is the graph
projection used for the unframed parabolic-root events. -/
theorem analyticSet_completedProperGHP_measurable_image {X : Type*}
    [MeasurableSpace X] [StandardBorelSpace X] (f : X → ProperGHP) (hf : Measurable f)
    (s : Set X) (hs : MeasurableSet s) :
    AnalyticSet ((fun x => (f x : ProperGHPCompletion)) '' s) := by
  obtain ⟨t,hBorel,hPolish⟩ := (inferInstance : StandardBorelSpace X).polish
  let : TopologicalSpace X := t
  let : BorelSpace X := hBorel
  let : PolishSpace X := hPolish
  let Y := ProperGHPCompletion
  let : MetricSpace Y := inferInstanceAs (MetricSpace ProperGHPCompletion)
  let : CompleteSpace Y := inferInstanceAs (CompleteSpace ProperGHPCompletion)
  let : SeparableSpace Y := inferInstanceAs (SeparableSpace ProperGHPCompletion)
  let : PolishSpace Y := inferInstance
  let p (x : X) : Y := f x
  have hp : Measurable p := (UniformSpace.Completion.continuous_coe ProperGHP).measurable.comp hf
  let T : Set (X × Y) := {z | z.1 ∈ s ∧ p z.1 = z.2}
  have hT : MeasurableSet T := (hs.preimage measurable_fst).inter
    (measurableSet_eq_fun (hp.comp measurable_fst) measurable_snd)
  have he : Prod.snd '' T = p '' s := by
    ext y
    constructor
    · rintro ⟨⟨x,z⟩,⟨hx,hz⟩,hzy⟩
      exact ⟨x,hx,hz.trans hzy⟩
    · rintro ⟨x,hx,hxy⟩
      exact ⟨(x,p x),⟨hx,rfl⟩,hxy⟩
  change AnalyticSet (p '' s)
  rw [←he]
  exact hT.analyticSet.image_of_continuousOn continuous_snd.continuousOn

/-- Analyticity in the Polish completion proves universal measurability
on the original proper measured carrier. -/
theorem nullMeasurableSet_of_completed_analytic (B : Set ProperGHP)
    (hAnalytic : AnalyticSet ((fun c : ProperGHP => (c : ProperGHPCompletion)) '' B))
    (μ : ProbabilityMeasure ProperGHP) : NullMeasurableSet B (μ : Measure ProperGHP) := by
  let i (c : ProperGHP) : ProperGHPCompletion := c
  have hi : Measurable i := (UniformSpace.Completion.continuous_coe ProperGHP).measurable
  let ν := μ.map i
  have hν : (ν : Measure ProperGHPCompletion) = (μ : Measure ProperGHP).map i :=
    ProbabilityMeasure.toMeasure_map μ
  have hC := MeasureTheory.AnalyticSet.nullMeasurableSet hAnalytic (ν : Measure ProperGHPCompletion)
  rw [hν] at hC
  have hOld := hC.preimage (hi.quasiMeasurePreserving (μ : Measure ProperGHP))
  have he : i ⁻¹' (i '' B) = B :=
    (UniformSpace.Completion.coe_injective ProperGHP).preimage_image B
  exact he ▸ hOld

/-- The exact analytic image of the parabolic event is sufficient.
Neither completion nor pullback changes the measure on the actual quotient. -/
theorem nullMeasurableSet_nonparabolic_of_analytic
    (hAnalytic : AnalyticSet completedParabolicClassSet)
    (μ : ProbabilityMeasure ProperGHP) :
    NullMeasurableSet {c : ProperGHP | ¬ ParabolicClass c} (μ : Measure ProperGHP) :=
  (nullMeasurableSet_of_completed_analytic parabolicClassSet hAnalytic μ).compl

end WP.V5.Geometry.ConformalNormal
