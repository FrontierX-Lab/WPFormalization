import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.OriginalWPPrimitiveLengthProcess
import Papers.WP.Proof.Local.SurfaceRooting.SourceLaw
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! The original WP surface, its physical primitive length point measure,
and its area-and-angle root fit into one genuine measurable probability law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.SurfaceRooting

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

private def wpSurfaceFrameKernel (B : SourceBundle A hc) (g n : ℕ) (hs : WP.Stable g n) :
    Kernel (G.Moduli g n (fun _ => 0)) SurfaceGroup where
  toFun X := surfaceFrameLaw (B.cofiniteGroup g n hs X)
  measurable' := measurable_sourceSurfaceLaw B g n hs

private instance (B : SourceBundle A hc) (g n : ℕ) (hs : WP.Stable g n) :
    IsMarkovKernel (wpSurfaceFrameKernel B g n hs) :=
  ⟨fun X => surfaceFrameLaw_isProbability (B.cofiniteGroup g n hs X)⟩

/-- Sample one original WP surface; its same physical length process and
its own original area-and-angle root are the two retained coordinates. -/
def originalRootedPrimitiveLengthLaw (D : ClassicalBorderedTypeSource S) :
    Measure (Measure ℝ × SurfaceGroup) :=
  ((wpProbability G g n).compProd (wpSurfaceFrameKernel B g n hs)).map
    (fun p => (originalWPPrimitiveLengthProcess D (fun _ => 0) (fun _ => le_rfl) p.1, p.2))

/-- The two marginals are the original WP primitive process and the
original rooted surface law used by the local geometric constructions. -/
theorem originalRootedPrimitiveLengthLaw_probability (D : ClassicalBorderedTypeSource S) :
    let f := originalWPPrimitiveLengthProcess D (fun _ => 0) (fun _ => le_rfl)
    let μ := wpProbability G g n
    let ν := originalRootedPrimitiveLengthLaw D
    IsProbabilityMeasure ν ∧ ν.fst = μ.map f ∧ ν.snd = surfaceRootedWPLaw B g n hs := by
  intro f μ ν
  let κ := wpSurfaceFrameKernel B g n hs
  have hf : Measurable f := measurable_originalWPPrimitiveLengthProcess D _ _
  have hLaw : IsProbabilityMeasure (μ.map f) :=
    (actual_original_wp_primitive_length_process_probability D (fun _ => 0) (fun _ => le_rfl)).1
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mp hLaw
  let F (p : G.Moduli g n (fun _ => 0) × SurfaceGroup) := (f p.1, p.2)
  have hF : Measurable F := (hf.comp measurable_fst).prodMk measurable_snd
  change IsProbabilityMeasure ((μ.compProd κ).map F) ∧
    ((μ.compProd κ).map F).fst = μ.map f ∧
    ((μ.compProd κ).map F).snd = surfaceRootedWPLaw B g n hs
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hF]
    change (μ.compProd κ).map (f ∘ Prod.fst) = _
    rw [← Measure.map_map hf measurable_fst]
    change ((μ.compProd κ).fst).map f = _
    rw [Measure.fst_compProd]
  · rw [Measure.snd, Measure.map_map measurable_snd hF]
    change (μ.compProd κ).snd = _
    exact Measure.snd_compProd μ κ

end WP.V5.Local.BorderedSource
