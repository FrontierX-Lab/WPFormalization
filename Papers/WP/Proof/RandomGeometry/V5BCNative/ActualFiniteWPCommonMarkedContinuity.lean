import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPShapeCentres
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPCommonMarkedFamily
import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.Atlas

/-! A fixed strict finite shape gives a continuous original marked
family through its literal finite cusp-word evaluations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot SideDevelopment CyclicReroot FiniteForestCoding OpeningHead

/-- All crossover shifts in a fixed address are the actual relative
side-centre shifts. -/
def actualFiniteShapeRelativeAddress (s : Shape) (z : Coordinates s) (p : List Bool) : PSL2 :=
  p.reverseRecOn
    (developingStep 0 0 (0 + actualFiniteShapeRelativeCentre s z [] 0))
    (fun q b a => a * developingStep (childSide b) 0
      (actualFiniteShapeRelativeCentre s z q (childSide b) +
        actualFiniteShapeRelativeCentre s z (q ++ [b]) 0))

theorem continuous_actual_finite_shape_relative_address (s : Shape) (p : List Bool) :
    Continuous (fun z => actualFiniteShapeRelativeAddress s z p) := by
  induction p using List.reverseRecOn with
  | nil =>
    have h0 : Continuous (fun _ : Coordinates s => (0 : ℝ)) := continuous_const
    have h := (continuous_developingStep 0 0).comp
      (h0.add (continuous_actual_finite_shape_relative_centre s [] 0))
    convert h using 1
    funext z
    simp only [actualFiniteShapeRelativeAddress,List.reverseRecOn_nil,Function.comp_apply,
      Pi.add_apply]
  | append_singleton p b ih =>
    have h := ih.mul ((continuous_developingStep (childSide b) 0).comp
      ((continuous_actual_finite_shape_relative_centre s p (childSide b)).add
        (continuous_actual_finite_shape_relative_centre s (p ++ [b]) 0)))
    convert h using 1
    funext z
    simp only [actualFiniteShapeRelativeAddress,List.reverseRecOn_concat,Function.comp_apply,
      Pi.add_apply,Pi.mul_apply]

theorem actual_finite_shape_relative_address_readout (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (p : List Bool) :
    actualFiniteShapeRelativeAddress s (bcFiniteForestLogLambdaRatios s x) p =
      addressDevelopment (.inl ⟨s, x⟩) p := by
  induction p using List.reverseRecOn with
  | nil =>
    simp only [actualFiniteShapeRelativeAddress,addressDevelopment,List.reverseRecOn_nil,
      actual_finite_shape_relative_centre_readout s x hx]
    rfl
  | append_singleton p b ih =>
    simp only [actualFiniteShapeRelativeAddress,addressDevelopment,List.reverseRecOn_concat,
      actual_finite_shape_relative_centre_readout s x hx] at ih ⊢
    rw [ih]

private theorem actual_finite_leaf_address (s : Shape) (x : Coordinates s) (i : LeafIndex s) :
    (actualLeafIndexEquiv ⟨s, x⟩ i).val.val =
      vertexAddress s (vertexPartitionEquiv s (.inr i)) := by
  change (vertexIndexToAddress ⟨s, x⟩ (vertexPartitionEquiv s (.inr i))).val =
    vertexAddress s (vertexPartitionEquiv s (.inr i))
  rcases vertexPartitionEquiv s (.inr i) with _ | _
  · rfl
  · rfl

/-- The original labelled leaf fold is a continuous matrix word in the
actual relative shape parameters. -/
def actualFiniteShapeRelativeFold (s : Shape) (z : Coordinates s) (i : LeafIndex s) : PSL2 :=
  let M := match vertexAddress s (vertexPartitionEquiv s (.inr i)) with
    | none => 1
    | some p => actualFiniteShapeRelativeAddress s z p
  M * leafTranslation * M⁻¹

theorem continuous_actual_finite_shape_relative_fold (s : Shape) (i : LeafIndex s) :
    Continuous (fun z => actualFiniteShapeRelativeFold s z i) := by
  unfold actualFiniteShapeRelativeFold
  cases vertexAddress s (vertexPartitionEquiv s (.inr i)) with
  | none => exact continuous_const
  | some p =>
    have h := continuous_actual_finite_shape_relative_address s p
    exact (h.mul continuous_const).mul h.inv

theorem actual_finite_shape_relative_fold_readout (s : Shape) (x : Coordinates s)
    (hx : StrictAdmissible 0 s x) (D : DevelopingAtlas (.inl ⟨s, x⟩)) (i : LeafIndex s) :
    actualFiniteShapeRelativeFold s (bcFiniteForestLogLambdaRatios s x) i =
      foldGenerator D (actualLeafIndexEquiv ⟨s, x⟩ i).val := by
  simp only [actualFiniteShapeRelativeFold,foldGenerator,CodeCoordinates.actual_chart_eq_chartAt,
    actual_finite_leaf_address s x i]
  cases vertexAddress s (vertexPartitionEquiv s (.inr i)) with
  | none => rfl
  | some p =>
    simp only [CodeCoordinates.chartAt,actual_finite_shape_relative_address_readout s x hx]

private theorem continuous_actual_finite_shape_log_ratio_coordinates (s : Shape) :
    Continuous (fun x : {x : Coordinates s // StrictAdmissible 0 s x} =>
      bcFiniteForestLogLambdaRatios s x.val) := by
  apply continuous_pi
  intro j
  have h : ContinuousOn bcAngleLogLambdaRatios actualBCTwoLeafOpenCell := by
    intro p hp
    exact (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2).continuousAt
      |>.continuousWithinAt
  exact h.comp_continuous ((continuous_apply j).comp continuous_subtype_val)
    (fun x => actual_bc_strict_node_angles s 0 x.val x.property j)

/-- The original finite common-shape family varies continuously in one
fixed marked representation space, for any geometric realization choices. -/
theorem continuous_actual_finite_common_shape_representation {s : Shape}
    (x : Coordinates s) (R : FiniteRealization ⟨s, x⟩)
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y}, FiniteRealization ⟨s, y.val⟩) :
    Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
      actualFiniteCommonShapeRepresentation x y.val R (S y)) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro d
  obtain ⟨w,rfl⟩ := (actualFiniteShapeWordEquiv x R).surjective d
  change Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
    (actualFiniteCommonShapeRepresentation x y.val R (S y)).hom
      (actualFiniteShapeWordEquiv x R w))
  have hWord : (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
      (actualFiniteCommonShapeRepresentation x y.val R (S y)).hom
      (actualFiniteShapeWordEquiv x R w)) =
      (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
        (actualFiniteShapeWordEquiv y.val (S y) w : PSL2)) :=
    funext fun y => actual_finite_common_shape_representation_word x y.val R (S y) w
  rw [hWord]
  clear hWord
  have h (i : LeafIndex s) :
      Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
        (actualFiniteShapeWordEquiv y.val (S y) (FreeGroup.of i) : PSL2)) := by
    have he : (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
        (actualFiniteShapeWordEquiv y.val (S y) (FreeGroup.of i) : PSL2)) =
        (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
          actualFiniteShapeRelativeFold s (bcFiniteForestLogLambdaRatios s y.val) i) :=
      funext fun y =>
        (congrArg Subtype.val (actual_finite_shape_word_equiv_leaf y.val (S y) i)).trans
          (actual_finite_shape_relative_fold_readout s y.val y.property (S y).geometry.atlas i).symm
    rw [he]
    exact (continuous_actual_finite_shape_relative_fold s i).comp
      (continuous_actual_finite_shape_log_ratio_coordinates s)
  induction w using FreeGroup.induction_on with
  | one => simpa only [map_one,Subgroup.coe_one] using
      (continuous_const : Continuous
        (fun _ : {y : Coordinates s // StrictAdmissible 0 s y} => (1 : PSL2)))
  | of i => exact h i
  | inv_of i _ =>
    convert (h i).inv using 1
    funext y
    simp only [map_inv,Subgroup.coe_inv,Pi.inv_apply]
  | mul a b ha hb =>
    convert ha.mul hb using 1
    funext y
    simp only [map_mul,Subgroup.coe_mul,Pi.mul_apply]

/-- The continuously varying original normalized representatives give
the same continuous family in the genuine marked quotient. -/
theorem continuous_actual_finite_common_shape_marked_family {s : Shape}
    (hc : ClassicalOrientedFiniteEndsMarking) (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (R : ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩)
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩) :
    Continuous (fun y : {y : Coordinates s // StrictAdmissible 0 s y} =>
      toMarkedClass (actualFiniteCommonShapeMarkedRepresentation hc hx y.property R (S y))) := by
  have h := continuous_actual_finite_common_shape_representation x R.val (fun y => (S y).val)
  exact continuous_quot_mk.comp (h.subtype_mk _)

end WP.V5.Brownian.BC.FiniteForestGeometry
