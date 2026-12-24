import Papers.WP.Proof.AlgebraicGeometry.ActualStableChartUniversalSpan

/-! Restriction of a universal marked comparison to a chart on an open subscheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W) (t : V ⟶ S) (k : W ⟶ V)

/-- Lift the right map of a span through the base change of the target family. -/
def liftRight (e : k ≫ t = C.right) :
    MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) W := by
  let z := pullback.lift C.toRight (C.projection ≫ k) (show C.toRight ≫ F.prestable.projection =
    (C.projection ≫ k) ≫ t by rw [Category.assoc, e, C.rightCart.w])
  have hz : z ≫ pullback.fst F.prestable.projection t = C.toRight := pullback.lift_fst _ _ _
  have hp : z ≫ pullback.snd F.prestable.projection t = C.projection ≫ k :=
    pullback.lift_snd _ _ _
  refine {
    curve := C.curve
    projection := C.projection
    left := C.left
    right := k
    comm := by rw [← Category.assoc, e, C.comm]
    toLeft := C.toLeft
    toRight := z
    leftCart := C.leftCart
    rightCart := ?_
    marks := C.marks
    section_eq := C.section_eq
    leftMarks := C.leftMarks
    rightMarks := ?_ }
  · apply IsPullback.of_right _ hp (IsPullback.of_hasPullback _ _)
    rw [hz, e]
    exact C.rightCart
  intro i
  apply pullback.hom_ext
  · rw [Category.assoc, hz, C.rightMarks, ← e, Category.assoc, Category.assoc]
    exact congrArg (fun u => k ≫ u) (cartesianMarks_fst _ _ _ F.prestable.section_eq i).symm
  · rw [Category.assoc, hp, ← Category.assoc, C.section_eq, Category.id_comp, Category.assoc]
    exact (Category.comp_id k).symm.trans (congrArg (fun u => k ≫ u)
      (cartesianMarks_snd _ _ _ F.prestable.section_eq i).symm)

theorem liftRight_fst (e : k ≫ t = C.right) :
    (C.liftRight t k e).toRight ≫ pullback.fst F.prestable.projection t = C.toRight :=
  pullback.lift_fst _ _ _

theorem liftRight_snd (e : k ≫ t = C.right) :
    (C.liftRight t k e).toRight ≫ pullback.snd F.prestable.projection t = C.projection ≫ k :=
  pullback.lift_snd _ _ _

/-- Forget the factorization of the right target along the chart morphism. -/
def composeRight {U : Scheme.{0}}
    (B : MarkedChartSpan q (t ≫ p) G (cartesianStableFamily F t) U) :
    MarkedChartSpan q p G F U where
  curve := B.curve
  projection := B.projection
  left := B.left
  right := B.right ≫ t
  comm := B.comm.trans (Category.assoc _ _ _).symm
  toLeft := B.toLeft
  toRight := B.toRight ≫ pullback.fst F.prestable.projection t
  leftCart := B.leftCart
  rightCart := B.rightCart.paste_horiz (IsPullback.of_hasPullback _ _)
  marks := B.marks
  section_eq := B.section_eq
  leftMarks := B.leftMarks
  rightMarks i := by
    rw [← Category.assoc, B.rightMarks, Category.assoc, Category.assoc]
    exact congrArg (fun u => B.right ≫ u) (cartesianMarks_fst _ _ _ F.prestable.section_eq i)

/-- If the universal parameter lands in a subobject of the target, the very same
parameter scheme represents comparison with the restricted family. -/
theorem universal_liftRight [Mono t] (e : k ≫ t = C.right) (hc : C.Universal) :
    (C.liftRight t k e).Universal := by
  intro U D
  let B := composeRight t D
  obtain ⟨f, ⟨hl, hr, z, hz, hz₁, hz₂⟩, hu⟩ := hc B
  have hfk : f ≫ k = D.right := by
    apply (cancel_mono t).mp
    rw [Category.assoc, e, hr]
    rfl
  refine ⟨f, ⟨hl, hfk, z, hz, hz₁, ?_⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, C.liftRight_fst]
      exact hz₂
    · rw [Category.assoc, C.liftRight_snd, ← Category.assoc, hz]
      change (D.projection ≫ f) ≫ k = _
      rw [Category.assoc, hfk]
      exact D.rightCart.w.symm
  rintro g ⟨hg, hg', w, hw, hw₁, hw₂⟩
  apply hu
  refine ⟨hg, ?_, w, hw, hw₁, ?_⟩
  · change g ≫ C.right = D.right ≫ t
    rw [← e, ← Category.assoc, show g ≫ k = D.right from hg']
  · change w ≫ C.toRight = D.toRight ≫ pullback.fst F.prestable.projection t
    rw [← C.liftRight_fst t k e, ← Category.assoc, hw₂]

/-- The classifying map of a comparison with a smooth family factors through the
full smooth-family open on the right. -/
theorem smooth_parameter [SmoothOfRelativeDimension 1 G.prestable.projection]
    [IsProper F.prestable.projection] [Flat F.prestable.projection]
    [LocallyOfFinitePresentation F.prestable.projection] :
    Set.range C.right ⊆ Set.range (actualSmoothFamilyOpen F.prestable.projection 1).ι := by
  apply (actualSmoothFamilyOpen_iff _ _ _).mpr
  have hp : SmoothOfRelativeDimension 1 C.projection :=
    MorphismProperty.of_isPullback C.leftCart inferInstance
  rw [← C.rightCart.isoPullback_inv_snd]
  exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1) _ _ hp

end MarkedChartSpan
end WP.AlgebraicGeometry.MarkedCurves
