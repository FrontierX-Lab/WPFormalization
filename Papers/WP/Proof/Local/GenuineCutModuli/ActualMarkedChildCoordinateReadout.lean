import Papers.WP.Proof.Local.GenuineCutModuli.MarkedCutJointCoordinates
import Papers.WP.Proof.Local.GenuineCutModuli.PositiveCutFNCoordinateProduct

/-! The child coordinates obtained from the given actual marked
restriction are measurable, and reconstruct that exact restriction. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false

open MeasureTheory
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

/-- Read the full coordinates of the original child marked classes. -/
def actualMarkedChildCoordinates (p : MarkedParameters W₀ D st) : CutFNPositiveChildren D :=
  fun c => ((J.typeSource _ _ (st c)).family.coordinates _
    (cutLengthFace D p.1 c).nonnegative).chart (p.2 c)

theorem measurable_actualMarkedChildCoordinates :
    Measurable (actualMarkedChildCoordinates W₀ J D st) := by
  apply measurable_pi_iff.mpr
  intro c
  let C := J.joint _ _ (st c) (zeroSlots D c)
  have h : Measurable (fun p : MarkedParameters W₀ D st => (markedParametersToTotal W₀ D st p).2 c) :=
    (measurable_pi_apply c).comp (measurable_snd.comp (comap_measurable (markedParametersToTotal W₀ D st)))
  have hChart : Measurable (fun p : MarkedParameters W₀ D st =>
      (C.chart ((markedParametersToTotal W₀ D st p).2 c)).2) :=
    measurable_snd.comp (C.chart.measurable.comp h)
  convert hChart using 1
  funext p
  change actualMarkedChildCoordinates W₀ J D st p c =
    (C.chart (markedSlice (pieceReference W₀ D st c) (cutLengthFace D p.1 c) (p.2 c))).2
  have hSlice := C.chart_slice (cutLengthFace D p.1 c) (p.2 c)
  exact (congrArg Prod.snd hSlice).symm

theorem measurable_markedParameters_lengths :
    Measurable (fun p : MarkedParameters W₀ D st => p.1) :=
  (measurable_fst.comp (comap_measurable (markedParametersToTotal W₀ D st))).subtype_mk

/-- Read and reinsert at the original dependent length vector. -/
theorem markedCutOfJointCoordinates_actualMarkedChildCoordinates (p : MarkedParameters W₀ D st) :
    markedCutOfJointCoordinates W₀ J D st p.1 (actualMarkedChildCoordinates W₀ J D st p) = p := by
  obtain ⟨a,p⟩ := p
  apply congrArg (Sigma.mk a)
  funext c
  exact Homeomorph.symm_apply_apply _ (p c)

end WP.V5.GenuineChildCut
