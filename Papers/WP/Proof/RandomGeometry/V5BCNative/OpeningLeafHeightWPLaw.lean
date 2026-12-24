import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningLeafHeight
import Papers.WP.Proof.RandomGeometry.V5BCNative.GeometryLaw.FiniteWPLaw

/-! The (O.1) angular height tail on the original normalized cusped WP
source, by the independent BC finite dictionary. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
universe u v w

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.External.HyperbolicPacking

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

variable {B : SourceBundle A hcomplete} {N : ℕ} {hs : WP.Stable 0 (N+2)}
  {W : ClassicalWPTypeSource B 0 (N+2) hs} {F : ClassicalFiniteGeometrySource}

/-- The actual first labelled cusp in the source chart, read with the
(O.1) height normalization. -/
def originalWPLeafHeight (D : ClassicalFiniteWPDictionary B N hs W F)
    (X : G.Moduli 0 (N+2) (fun _ => 0)) : ℝ :=
  openingLeafHeight (openingHeadAngles (D.encode X).1)

theorem originalWPLeafHeight_measurable (D : ClassicalFiniteWPDictionary B N hs W F) :
    Measurable (originalWPLeafHeight D) :=
  openingLeafHeight_measurable.comp (openingHeadAngles_measurable.comp
    (measurable_fst.comp D.measurable_encode))

/-- The inverse-square bound is uniform in the original number of cusps and
uses the same WP source measure and labelled root as the finite encoding. -/
theorem original_wp_opening_leaf_height_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (B : SourceBundle A hcomplete)
      (hs : WP.Stable 0 (N+2)) (W : ClassicalWPTypeSource B 0 (N+2) hs)
      (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs W F),
      ∀ t : ℝ, 2 ≤ t →
        WP.External.wpProbability G 0 (N+2) {X | t < originalWPLeafHeight D X} ≤
          ENNReal.ofReal (C/t^2) := by
  obtain ⟨C,hC,h⟩ := original_opening_leaf_height_tail
  refine ⟨C,hC,?_⟩
  intro N hN B hs W F D t ht
  let U : Set FiniteTree := {t' | t < openingLeafHeight (openingHeadAngles t')}
  have hU : MeasurableSet U := measurableSet_lt measurable_const
    (openingLeafHeight_measurable.comp openingHeadAngles_measurable)
  change WP.External.wpProbability G 0 (N+2) ((fun X => (D.encode X).1) ⁻¹' U) ≤ _
  have hm : Measurable (fun X => (D.encode X).1) := measurable_fst.comp D.measurable_encode
  rw [← Measure.map_apply hm hU,
    D.normalized_tree_law]
  exact h N hN t ht

end WP.V5.Brownian.BC.OpeningHead
