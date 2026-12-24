import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeNaturality

/-! Composition of actual isomorphisms on the fibre product of the two comparison schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Composable

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {A B C : CommRingCat.{0}}
    {p : Spec A ⟶ ground} {q : Spec B ⟶ ground} {r : Spec C ⟶ ground}
    {F : StableMarkedCurveFamily (Spec A) 4 0} {G : StableMarkedCurveFamily (Spec B) 4 0}
    {K : StableMarkedCurveFamily (Spec C) 4 0}
    (D : EtaleComparison p q F G) (E : EtaleComparison q r G K)
    (J : EtaleComparison p r F K)

abbrev space := pullback D.span.right E.span.left
abbrev first := pullback.fst D.span.right E.span.left
abbrev second := pullback.snd D.span.right E.span.left

theorem affine : IsAffine (space D E) := by
  let _ := D.isAffine Newton.stable
  let _ := E.isAffine Newton.stable
  unfold space
  infer_instance

theorem first_etale : Etale (first D E) := by
  let _ := E.left
  unfold first
  infer_instance

theorem second_etale : Etale (second D E) := by
  let _ := D.right
  unfold second
  infer_instance

def front := D.span.reindex (first D E)
def back := E.span.reindex (second D E)

theorem agree : (front D E).right = (back D E).left := pullback.condition

local notation "U" => front D E
local notation "V" => back D E

/-- Identify the two common curves via their Cartesian arrows to the middle family. -/
def identify : (U).curve ⟶ (V).curve :=
  (V).leftCart.lift (U).toRight (U).projection (by rw [(U).rightCart.w,agree])

theorem identify_left : identify D E ≫ (V).toLeft = (U).toRight :=
  (V).leftCart.lift_fst _ _ _

theorem identify_projection : identify D E ≫ (V).projection = (U).projection :=
  (V).leftCart.lift_snd _ _ _

theorem identify_cart :
    IsPullback (identify D E) (U).projection (V).projection (𝟙 (space D E)) := by
  apply IsPullback.of_right _ (by rw [identify_projection,Category.comp_id]) (V).leftCart
  rw [identify_left, Category.id_comp,← agree]
  exact (U).rightCart

theorem far_cart :
    IsPullback (identify D E ≫ (V).toRight) (U).projection K.prestable.projection
      (V).right := by
  have h := (identify_cart D E).paste_horiz (V).rightCart
  rw [Category.id_comp] at h
  exact h

/-- The second comparison expressed on the same curve as the first one. -/
def middle : MarkedChartSpan q r G K (space D E) where
  curve := (U).curve
  projection := (U).projection
  left := (U).right
  right := (V).right
  comm := by rw [agree,(V).comm]
  toLeft := (U).toRight
  toRight := identify D E ≫ (V).toRight
  leftCart := (U).rightCart
  rightCart := far_cart D E
  marks := (U).marks
  section_eq := (U).section_eq
  leftMarks := (U).rightMarks
  rightMarks i := Fin.elim0 i

/-- The composite comparison of the first and third families. -/
def outer : MarkedChartSpan p r F K (space D E) where
  curve := (U).curve
  projection := (U).projection
  left := (U).left
  right := (V).right
  comm := by rw [(U).comm,agree,(V).comm]
  toLeft := (U).toLeft
  toRight := identify D E ≫ (V).toRight
  leftCart := (U).leftCart
  rightCart := far_cart D E
  marks := (U).marks
  section_eq := (U).section_eq
  leftMarks := (U).leftMarks
  rightMarks i := Fin.elim0 i

theorem front_factors : (U).Factors D.span (first D E) :=
  ⟨rfl,rfl,pullback.fst _ _,pullback.condition,rfl,rfl⟩

theorem middle_factors : (middle D E).Factors E.span (second D E) := by
  let b := pullback.fst E.span.projection (second D E)
  refine ⟨(agree D E).symm,rfl,identify D E ≫ b,?_,?_,?_⟩
  · rw [Category.assoc, show b ≫ E.span.projection = (V).projection ≫ second D E from
      pullback.condition,← Category.assoc,identify_projection]
    rfl
  · rw [Category.assoc]
    exact identify_left D E
  · rw [Category.assoc]
    rfl

/-- The map to the isomorphism scheme representing composition. -/
def compose : space D E ⟶ J.W := (J.universal (outer D E)).choose

theorem compose_factors : (outer D E).Factors J.span (compose D E J) :=
  (J.universal (outer D E)).choose_spec.1

theorem compose_left : compose D E J ≫ J.span.left = first D E ≫ D.span.left :=
  (compose_factors D E J).1

theorem compose_right : compose D E J ≫ J.span.right = second D E ≫ E.span.right :=
  (compose_factors D E J).2.1

theorem compose_etale : Etale (compose D E J) := by
  let _ := first_etale D E
  let _ := D.left
  let _ := J.left
  have h : Etale (compose D E J ≫ J.span.left) := by
    rw [compose_left]
    infer_instance
  exact Etale.of_comp _ J.span.left

/-- The cocycle law in global regular functions on the genuine triple overlap. -/
theorem compare_comp (s : Primal 4 F.prestable.projection) (t : Primal 4 G.prestable.projection)
    (w : Primal 4 K.prestable.projection) :
    (D.whole.compare s t).map (first D E).appTop.hom *
      (E.whole.compare t w).map (second D E).appTop.hom =
        (J.whole.compare s w).map (compose D E J).appTop.hom := by
  let _ := affine D E
  let _ := first_etale D E
  let _ := second_etale D E
  let _ := D.left
  let _ := D.right
  let _ := E.right
  have ha : Etale (U).left := by
    change Etale (first D E ≫ D.span.left)
    infer_instance
  have hb : Etale (U).right := by
    change Etale (first D E ≫ D.span.right)
    infer_instance
  have hc : Etale (V).right := by
    change Etale (second D E ≫ E.span.right)
    infer_instance
  rw [compare_along D (U) ha hb _ (first_etale D E) (front_factors D E),
    compare_along E (middle D E) hb hc _ (second_etale D E) (middle_factors D E),
    compare_along J (outer D E) ha hc _ (compose_etale D E J) (compose_factors D E J)]
  exact (onAffine (U) ha hb).triple s t ((onAffine (outer D E) ha hc).fromRight w)

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Composable
