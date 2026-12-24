import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingLengthView

/-! Assemble the parent measured chart from the signed physical FN readout. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}

variable {V : LengthView μ r} {w : S.Words} {pr : ℝ × ℝ → E}

abbrev Raw (D : MulticurveCutData n r) := (Fin r → ℝ) × CutFNPositiveChildren D

abbrev rawMeasure (D : MulticurveCutData n r) : Measure (Raw D) :=
  volume.prod (Measure.pi fun c => positiveCoordinateMeasure (D.genus c) (D.boundaryCount c))

theorem rawSigma (D : MulticurveCutData n r) : SigmaFinite (rawMeasure D) := by
  let _ (c : Fin D.components) :
      SigmaFinite (positiveCoordinateMeasure (D.genus c) (D.boundaryCount c)) :=
    SigmaFinite.of_map _ measurable_subtype_coe.aemeasurable
      (by rw [positiveCoordinateMeasure_map]; infer_instance)
  unfold rawMeasure
  infer_instance

/-- Data in adapted coordinates. The readout need not be assumed bijective or
measure preserving. Both facts follow from the signed twist identity. -/
structure Adapted (S : Fixed) (V : LengthView μ r) (w : S.Words) (pr : ℝ × ℝ → E) where
  D : MulticurveCutData S.n r
  base : S.X ≃ᵐ PositiveFNDomain S.g S.n
  adapted : MeasurePreserving base S.μ (positiveCoordinateMeasure S.g S.n)
  slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot D
  read : S.X → PositiveLengths r × Raw D
  measurable : Measurable read
  sign : Fin (pantsDimension S.g S.n) → ℝ
  oriented : ∀ i, sign i = 1 ∨ sign i = -1
  lengths : ∀ p, ((cutFNPositiveCoordinates D slot).symm (read (base.symm p))).val.1 = p.val.1
  twists : let q := (cutFNPositiveCoordinates D slot).symm ∘ read ∘ base.symm
    ∀ p i t, q (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate i (q p) (sign i*t)
  words : ∀ y, V.read (read y).1 = pr (readWords (S := S) y w)

namespace Adapted
variable (A : Adapted S V w pr)

theorem chart_exists : ∃ J : S.X ≃ᵐ PositiveLengths r × Raw A.D, (J : S.X → _) = A.read ∧
    MeasurePreserving J S.μ (positiveLengthMeasure.prod (rawMeasure A.D)) :=
  exists_measurePreserving_cut_product_chart A.D S.μ A.base A.adapted A.slot A.read
    A.measurable A.sign A.oriented A.lengths A.twists

def chart := A.chart_exists.choose

def glue (z : E × Raw A.D) : S.X := A.chart.symm (V.put z.1,z.2)

theorem glue_preserving [SFinite μ] :
    MeasurePreserving A.glue (μ.prod (rawMeasure A.D)) S.μ := by
  have he : MeasurePreserving A.chart.symm (positiveLengthMeasure.prod (rawMeasure A.D)) S.μ :=
    A.chart_exists.choose_spec.2.symm
  let _ := rawSigma A.D
  exact he.comp (V.put_preserving.prod (MeasurePreserving.id (rawMeasure A.D)))

theorem read_glue (t : E) (z : Raw A.D) : A.read (A.glue (t,z)) = (V.put t,z) := by
  rw [glue,← show (A.chart : S.X → _) = A.read from A.chart_exists.choose_spec.1]
  exact A.chart.apply_symm_apply _

theorem right : ∀ᵐ t ∂μ, ∀ z, pr (readWords (S := S) (A.glue (t,z)) w) = t := by
  filter_upwards [V.read_put] with t ht z
  rw [← A.words, A.read_glue]
  exact ht

end Adapted

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
