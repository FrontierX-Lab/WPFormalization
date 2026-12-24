import Papers.WP.Proof.AlgebraicGeometry.UniversalNodeLaurentCoordinates
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Arbitrary coefficient base change of the actual affine nodal chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial WP.Geometry.NodeAlgebra
open scoped Polynomial.Bivariate

namespace WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor

universe u

variable {B C D : Type u} [CommRing B] [CommRing C] [CommRing D]

private abbrev x (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (innerX B)
private abbrev y (a : B) : CoordinateRing B a := Ideal.Quotient.mk (equationIdeal B a) (outerY B)

/-- The original coefficient inclusion into the literal bivariate nodal quotient. -/
def coefficientHom (a : B) : B →+* CoordinateRing B a :=
  (Ideal.Quotient.mk (equationIdeal B a)).comp (Polynomial.C.comp Polynomial.C)

theorem coefficientHom_eq_algebraMap (a : B) :
    coefficientHom a = (algebraMap B (CoordinateRing B a) : B →+* CoordinateRing B a) := rfl

private def evaluate (f : B →+* D) (a : B) (p q : D) (h : p * q = f a) :
    CoordinateRing B a →+* D :=
  Ideal.Quotient.lift (equationIdeal B a) (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f p) q)
    (by
      intro z hz
      have he : equationIdeal B a ≤ RingHom.ker
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f p) q) := by
        rw [equationIdeal, Ideal.span_le]
        rintro _ ⟨rfl⟩
        change Polynomial.eval₂RingHom (Polynomial.eval₂RingHom f p) q (equation B a) = 0
        rw [equation, map_sub, map_mul]
        simp [innerX, outerY, h]
      exact he hz)

@[simp] private theorem evaluate_x (f : B →+* D) (a : B) (p q : D) (h : p * q = f a) :
    evaluate f a p q h (x a) = p := by simp [evaluate, innerX]

@[simp] private theorem evaluate_y (f : B →+* D) (a : B) (p q : D) (h : p * q = f a) :
    evaluate f a p q h (y a) = q := by simp [evaluate, outerY]

@[simp] private theorem evaluate_coeff (f : B →+* D) (a : B) (p q : D) (h : p * q = f a) (b : B) :
    evaluate f a p q h (coefficientHom a b) = f b := by
  simp [evaluate, coefficientHom]

/-- A map from the actual nodal quotient is determined by the coefficients and both coordinates. -/
theorem coordinateRingHom_ext (a : B) {p q : CoordinateRing B a →+* D}
    (hc : ∀ b, p (coefficientHom a b) = q (coefficientHom a b))
    (hx : p (x a) = q (x a)) (hy : p (y a) = q (y a)) : p = q := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext'
    · exact RingHom.ext hc
    · exact hx
  · exact hy

/-- The actual map on diagonal node quotients sends both coordinates to their namesakes. -/
def coefficientChange (f : B →+* C) (a : B) : CoordinateRing B a →+* CoordinateRing C (f a) :=
  evaluate ((coefficientHom (f a)).comp f) a (x (f a)) (y (f a))
    (coordinate_relation C (f a))

@[simp] theorem coefficientChange_x (f : B →+* C) (a : B) :
    coefficientChange f a (x a) = x (f a) := evaluate_x ..

@[simp] theorem coefficientChange_y (f : B →+* C) (a : B) :
    coefficientChange f a (y a) = y (f a) := evaluate_y ..

@[simp] theorem coefficientChange_coeff (f : B →+* C) (a b : B) :
    coefficientChange f a (coefficientHom a b) =
      coefficientHom (f a) (f b) := evaluate_coeff ..

variable (f : B →+* C) (a : B)

private abbrev originalGround : CommRingCat.of B ⟶ CommRingCat.of (CoordinateRing B a) :=
  CommRingCat.ofHom (coefficientHom a)
private abbrev newGround : CommRingCat.of C ⟶ CommRingCat.of (CoordinateRing C (f a)) :=
  CommRingCat.ofHom (coefficientHom (f a))
private abbrev changeMap : CommRingCat.of (CoordinateRing B a) ⟶ CommRingCat.of (CoordinateRing C (f a)) :=
  CommRingCat.ofHom (coefficientChange f a)

private theorem chartCoconeProduct (s : PushoutCocone (originalGround a) (CommRingCat.ofHom f)) :
    s.inl (x a) * s.inl (y a) = s.inr (f a) := by
  rw [← map_mul, coordinate_relation B a]
  change s.inl (coefficientHom a a) = s.inr (f a)
  exact ConcreteCategory.congr_hom s.condition a

private def chartCoconeDesc (s : PushoutCocone (originalGround a) (CommRingCat.ofHom f)) :
    CommRingCat.of (CoordinateRing C (f a)) ⟶ s.pt :=
  CommRingCat.ofHom (evaluate s.inr.hom (f a) (s.inl (x a)) (s.inl (y a)) (chartCoconeProduct f a s))

private theorem chartCoconeDesc_coeff (s : PushoutCocone (originalGround a) (CommRingCat.ofHom f)) (c : C) :
    chartCoconeDesc f a s (coefficientHom (f a) c) = s.inr c :=
  evaluate_coeff s.inr.hom (f a) (s.inl (x a)) (s.inl (y a)) (chartCoconeProduct f a s) c

private theorem chartCoconeDesc_x (s : PushoutCocone (originalGround a) (CommRingCat.ofHom f)) :
    chartCoconeDesc f a s (x (f a)) = s.inl (x a) :=
  evaluate_x s.inr.hom (f a) (s.inl (x a)) (s.inl (y a)) (chartCoconeProduct f a s)

private theorem chartCoconeDesc_y (s : PushoutCocone (originalGround a) (CommRingCat.ofHom f)) :
    chartCoconeDesc f a s (y (f a)) = s.inl (y a) :=
  evaluate_y s.inr.hom (f a) (s.inl (x a)) (s.inl (y a)) (chartCoconeProduct f a s)

/-- The literal coefficient-change square is a pushout without flatness assumptions. -/
theorem coefficientChange_isPushout :
    IsPushout (originalGround a) (CommRingCat.ofHom f) (changeMap f a) (newGround f a) := by
  have w : originalGround a ≫ changeMap f a = CommRingCat.ofHom f ≫ newGround f a := by
    exact CommRingCat.hom_ext (RingHom.ext (coefficientChange_coeff f a))
  refine ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (chartCoconeDesc f a) ?_ ?_ ?_⟩⟩
  · intro s
    apply CommRingCat.hom_ext
    apply coordinateRingHom_ext a
    · intro b
      change chartCoconeDesc f a s (coefficientChange f a (coefficientHom a b)) = _
      rw [coefficientChange_coeff]
      calc
        chartCoconeDesc f a s (coefficientHom (f a) (f b)) = s.inr (f b) := chartCoconeDesc_coeff f a s _
        _ = s.inl (coefficientHom a b) := (ConcreteCategory.congr_hom s.condition b).symm
    · change chartCoconeDesc f a s (coefficientChange f a (x a)) = _
      rw [coefficientChange_x]
      exact chartCoconeDesc_x f a s
    · change chartCoconeDesc f a s (coefficientChange f a (y a)) = _
      rw [coefficientChange_y]
      exact chartCoconeDesc_y f a s
  · intro s
    exact CommRingCat.hom_ext (RingHom.ext (chartCoconeDesc_coeff f a s))
  · intro s m hl hr
    apply CommRingCat.hom_ext
    apply coordinateRingHom_ext (f a)
    · intro c
      exact (ConcreteCategory.congr_hom hr c).trans (chartCoconeDesc_coeff f a s c).symm
    · have hx := ConcreteCategory.congr_hom hl (x a)
      change m (coefficientChange f a (x a)) = s.inl (x a) at hx
      rw [coefficientChange_x] at hx
      exact hx.trans (chartCoconeDesc_x f a s).symm
    · have hy := ConcreteCategory.congr_hom hl (y a)
      change m (coefficientChange f a (y a)) = s.inl (y a) at hy
      rw [coefficientChange_y] at hy
      exact hy.trans (chartCoconeDesc_y f a s).symm

/-- The actual nodal chart pulls back to the expected quotient over every affine test scheme. -/
theorem coefficientChange_isPullback :
    IsPullback (Spec.map (changeMap f a)) (Spec.map (newGround f a))
      (Spec.map (originalGround a)) (Spec.map (CommRingCat.ofHom f)) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (coefficientChange_isPushout f a)

/-- Coefficient change with the target equation expressed at the given equal parameter. -/
def coefficientChangeAt (b : C) (h : f a = b) : CoordinateRing B a →+* CoordinateRing C b :=
  h ▸ coefficientChange f a

@[simp] theorem coefficientChangeAt_x (b : C) (h : f a = b) :
    coefficientChangeAt f a b h (x a) = x b := by
  subst b
  exact coefficientChange_x f a

@[simp] theorem coefficientChangeAt_y (b : C) (h : f a = b) :
    coefficientChangeAt f a b h (y a) = y b := by
  subst b
  exact coefficientChange_y f a

@[simp] theorem coefficientChangeAt_coeff (b : C) (h : f a = b) (c : B) :
    coefficientChangeAt f a b h (coefficientHom a c) = coefficientHom b (f c) := by
  subst b
  exact coefficientChange_coeff f a c

/-- The same affine Cartesian square expressed in the chosen target node coordinates. -/
theorem coefficientChangeAt_isPullback (b : C) (h : f a = b) :
    IsPullback (Spec.map (CommRingCat.ofHom (coefficientChangeAt f a b h)))
      (Spec.map (originalGround b)) (Spec.map (originalGround a)) (Spec.map (CommRingCat.ofHom f)) := by
  subst b
  exact coefficientChange_isPullback f a

end WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
