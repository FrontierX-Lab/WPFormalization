import Papers.WP.Proof.RandomGeometry.V5BCNative.SmoothNativeBalls.OpenSubset
import Papers.WP.Proof.Geometry.ProperMeasuredTruncation.NestedBalls

/-! The SAME supplied isometry restricts with its exact point graph and
original comap measures. This exposes the graph missing from the existing
existential measured_closedBall theorem, whose proof is reused literally. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Brownian.BC.SmoothNativeBalls
open Set Metric MeasureTheory
open scoped NNReal
open WP.V5.MeasuredGeometry WP.V5.MeasuredGeometry.ProperTruncation

lemma restrict_same_isometry (X Y : PointedMeasured) (e : X ≃ᵢ Y)
    (he : e X.root=Y.root) (hm : X.measure.map e=Y.measure) (r : ℝ≥0) :
    ∃ er : closedBallSpace X r ≃ᵢ closedBallSpace Y r,
      er (closedBallSpace X r).root=(closedBallSpace Y r).root ∧
      (closedBallSpace X r).measure.map er=(closedBallSpace Y r).measure ∧
      ∀ z : closedBallSpace X r,(er z).val=e z.val := by
  have hp : ∀ x : X, x ∈ closedBall X.root (r : ℝ) ↔ e x ∈ closedBall Y.root (r : ℝ) := by
    intro x
    rw [← he]
    simp only [mem_closedBall, e.dist_eq]
  let er : closedBall X.root (r : ℝ) ≃ᵢ closedBall Y.root (r : ℝ) :=
    { toEquiv := e.toEquiv.subtypeEquiv hp
      isometry_toFun := fun _ _ => e.edist_eq _ _ }
  refine ⟨er, ?_, ?_, ?_⟩
  · apply Subtype.ext
    exact he
  · change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X)).map
        (er : closedBall X.root (r : ℝ) → closedBall Y.root (r : ℝ)) =
      Y.measure.comap (Subtype.val : closedBall Y.root (r : ℝ) → Y)
    apply (MeasurableEmbedding.subtype_coe isClosed_closedBall.measurableSet).map_injective
    rw [Measure.map_map measurable_subtype_coe er.continuous.measurable]
    have hcomp : (Subtype.val : closedBall Y.root (r : ℝ) → Y) ∘ er =
        e ∘ (Subtype.val : closedBall X.root (r : ℝ) → X) := rfl
    rw [hcomp, ← Measure.map_map e.continuous.measurable measurable_subtype_coe]
    change (X.measure.comap (Subtype.val : closedBall X.root (r : ℝ) → X) |>.map Subtype.val).map e =
      (Y.measure.comap (Subtype.val : closedBall Y.root (r : ℝ) → Y)).map Subtype.val
    rw [map_comap_subtype_coe isClosed_closedBall.measurableSet,
      map_comap_subtype_coe isClosed_closedBall.measurableSet]
    have hpre : e ⁻¹' closedBall Y.root (r : ℝ) = closedBall X.root (r : ℝ) := by
      rw [e.preimage_closedBall, ← he, e.symm_apply_apply]
    rw [← hpre, ← Measure.restrict_map e.continuous.measurable isClosed_closedBall.measurableSet, hm]
  · intro z
    rfl


lemma larger_ball_restrict_same_isometry (X Y : PointedMeasured) (r s : ℝ≥0)
    (hrs : r ≤ s) (e : closedBallSpace X s ≃ᵢ closedBallSpace Y s)
    (he : e (closedBallSpace X s).root=(closedBallSpace Y s).root)
    (hm : (closedBallSpace X s).measure.map e=(closedBallSpace Y s).measure) :
    ∃ er : closedBallSpace X r ≃ᵢ closedBallSpace Y r,
      er (closedBallSpace X r).root=(closedBallSpace Y r).root ∧
      (closedBallSpace X r).measure.map er=(closedBallSpace Y r).measure ∧
      ∀ z : closedBallSpace X r,(er z).val=
        (e ⟨z.val,z.property.trans (show (r : ℝ) ≤ s from hrs)⟩).val := by
  obtain ⟨E,hEr,hEm,hon⟩ := restrict_same_isometry (closedBallSpace X s) (closedBallSpace Y s) e he hm r
  let NX := nestedBallIsometry X r s hrs
  let NY := nestedBallIsometry Y r s hrs
  let er := (NX.trans E).trans NY.symm
  have hNX : MeasurePreserving NX (closedBallSpace X r).measure
      (closedBallSpace (closedBallSpace X s) r).measure :=
    ⟨NX.continuous.measurable,nestedBallIsometry_measure X r s hrs⟩
  have hNY : MeasurePreserving NY (closedBallSpace Y r).measure
      (closedBallSpace (closedBallSpace Y s) r).measure :=
    ⟨NY.continuous.measurable,nestedBallIsometry_measure Y r s hrs⟩
  have hE : MeasurePreserving E (closedBallSpace (closedBallSpace X s) r).measure
      (closedBallSpace (closedBallSpace Y s) r).measure := ⟨E.continuous.measurable,hEm⟩
  have hNYS := MeasurePreserving.symm NY.toHomeomorph.toMeasurableEquiv hNY
  refine ⟨er,?_,((hNYS.comp hE).comp hNX).map_eq,?_⟩
  · change NY.symm (E (NX (closedBallSpace X r).root))=(closedBallSpace Y r).root
    rw [nestedBallIsometry_root,hEr,←nestedBallIsometry_root Y r s hrs]
    exact NY.symm_apply_apply _
  · intro z
    exact congrArg Subtype.val (hon (NX z))

end WP.V5.Brownian.BC.SmoothNativeBalls
