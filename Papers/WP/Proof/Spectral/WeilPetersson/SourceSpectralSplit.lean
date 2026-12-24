import Papers.WP.Proof.Spectral.Cusps.ActualSpectralSplit
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! The spectral split for the atlas of the original marked WP family. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Task2.CriticalMoving.Wrappers

open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource

universe u v w

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B : WP.V5.Local.Joint.SourceBundle A hc}
  (W : ClassicalWPSource B)

/-- The split field for any proof of single-valuedness of the same closed graph. -/
theorem literal_source_spectralSplit (hG : SourceGraphCertificates W)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    Cusps.SpectralSplitIdentificationTarget
      ((literalCuspData W hG).atlas g n hs X) (hG g n hs X) := by
  let _ : MeasureTheory.IsFiniteMeasure (ActualPDE.surfaceArea (sourceLift W g n hs X).group) :=
    sourceLift_finiteArea W g n hs X
  exact Cusps.actual_spectralSplit _ _

/-- The marked surface alone supplies both the closed graph and the atlas. -/
theorem source_cusp_split (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    Cusps.SpectralSplitIdentificationTarget (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas
      (ActualOperator.closedDifferentialGraph_singleValued (sourceLift W g n hs X).group) :=
  literal_source_spectralSplit W
    (fun a b hab Y => ActualOperator.closedDifferentialGraph_singleValued
      (sourceLift W a b hab Y).group)
    g n hs X

end WP.V5.Task2.CriticalMoving.Wrappers
