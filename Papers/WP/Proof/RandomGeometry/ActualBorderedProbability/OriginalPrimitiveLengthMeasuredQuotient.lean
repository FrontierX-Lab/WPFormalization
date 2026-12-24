import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.OriginalRootedPrimitiveLengthLaw
import Papers.WP.Proof.Local.AreaRootedClasses.Law
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The whole measured pointed quotient of the same sampled WP surface
is the existing input to the proper GHP and Brownian observables. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.AreaRootedClasses WP.V5.Local.SurfaceRooting
open WP.V5.MeasuredGeometry
open WP.V5.Stage1.NativeQuotient

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
  {S : ClassicalWPTypeSource B g n hs}

/-- Observe the same physical primitive point measure and the whole original
measured pointed quotient, with no new root or area measure. -/
def originalPrimitiveLengthMeasuredQuotientLaw (D : ClassicalBorderedTypeSource S) :
    Measure (Measure ℝ × ProperGHP) :=
  (originalRootedPrimitiveLengthLaw D).map
    (fun p => (p.1, quotientClass quotientClassicalGeometry p.2))

/-- The whole-surface marginal is the exact WP proper GHP law used in
the local and Brownian branches, with the same unscaled physical area. -/
theorem originalPrimitiveLengthMeasuredQuotientLaw_probability (D : ClassicalBorderedTypeSource S) :
    let μ := originalPrimitiveLengthMeasuredQuotientLaw D
    IsProbabilityMeasure μ ∧
      μ.fst = (wpProbability G g n).map
        (originalWPPrimitiveLengthProcess D (fun _ => 0) (fun _ => le_rfl)) ∧
      μ.snd = wpGHPLaw quotientClassicalGeometry B g n hs := by
  intro μ
  let ν := originalRootedPrimitiveLengthLaw D
  let f := quotientClass quotientClassicalGeometry
  let F (p : Measure ℝ × SurfaceGroup) := (p.1, f p.2)
  have hf : Measurable f := measurable_quotientClass quotientClassicalGeometry
  have hF : Measurable F := measurable_fst.prodMk (hf.comp measurable_snd)
  obtain ⟨hProb, hFst, hSnd⟩ := originalRootedPrimitiveLengthLaw_probability D
  let : IsProbabilityMeasure ν := hProb
  change IsProbabilityMeasure (ν.map F) ∧ (ν.map F).fst = _ ∧ (ν.map F).snd = _
  refine ⟨(Measure.isProbabilityMeasure_map_iff hF.aemeasurable).mpr inferInstance, ?_, ?_⟩
  · rw [Measure.fst, Measure.map_map measurable_fst hF]
    exact hFst
  · rw [Measure.snd, Measure.map_map measurable_snd hF]
    change ν.map (f ∘ Prod.snd) = _
    rw [← Measure.map_map hf measurable_snd]
    change ν.snd.map f = (surfaceRootedWPLaw B g n hs).map f
    rw [show ν.snd = surfaceRootedWPLaw B g n hs from hSnd]

end WP.V5.Local.BorderedSource
