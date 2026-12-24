import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassAmbientRescaling
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMarkNaturality
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedBaseNaturality

/-! Unit changes of coordinates of the original homogeneous Weierstrass cubics. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization MvPolynomial
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R : Type*} [CommRing R]

private def formFactor (u : Rˣ) : R := (↑u⁻¹ : R) ^ 3

private def coordinateFactor (u : Rˣ) : Fin 3 → R := ![(↑u⁻¹ : R), 1, formFactor u]

private theorem coordinateFactor_one (i : Fin 3) : coordinateFactor (1 : Rˣ) i = 1 := by
  fin_cases i <;> simp [coordinateFactor, formFactor]

private theorem coordinateFactor_mul (u v : Rˣ) (i : Fin 3) :
    coordinateFactor (v * u) i = coordinateFactor u i * coordinateFactor v i := by
  fin_cases i
  · change (↑((v * u)⁻¹) : R) = ↑u⁻¹ * ↑v⁻¹
    rw [mul_inv_rev, Units.val_mul]
  · exact (one_mul (1 : R)).symm
  · change (↑((v * u)⁻¹) : R) ^ 3 = (↑u⁻¹ : R) ^ 3 * (↑v⁻¹ : R) ^ 3
    rw [mul_inv_rev, Units.val_mul, mul_pow]

private theorem ambientRescale_one (R : Type*) [CommRing R] :
    ambientRescale (1 : Rˣ) = RingHom.id (Ambient R) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact ambientRescale_C 1 r
  · intro i
    rw [ambientRescale_X]
    change C (coordinateFactor (1 : Rˣ) i) * X i = X i
    rw [coordinateFactor_one, map_one, one_mul]

private theorem ambientRescale_comp (u v : Rˣ) :
    (ambientRescale u).comp (ambientRescale v) = ambientRescale (v * u) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, ambientRescale_C]
  · intro i
    simp only [RingHom.comp_apply, ambientRescale_X, map_mul, ambientRescale_C]
    change C (coordinateFactor v i) * (C (coordinateFactor u i) * X i) =
      C (coordinateFactor (v * u) i) * X i
    rw [coordinateFactor_mul, map_mul]
    ring

private theorem ambientRescale_inverse (u : Rˣ) :
    (ambientRescale u⁻¹).comp (ambientRescale u) = RingHom.id _ := by
  rw [ambientRescale_comp, mul_inv_cancel, ambientRescale_one]

private theorem ambientRescale_homogeneous (u : Rˣ) (p : Ambient R) (n : ℕ) (hp :
  p.IsHomogeneous n) :
    (ambientRescale u p).IsHomogeneous n := by
  have hg (i : Fin 3) : (C (coordinateFactor u i) * X i : Ambient R).IsHomogeneous 1 :=
    (isHomogeneous_X R i).C_mul _
  change (eval₂ C (fun i => C (coordinateFactor u i) * X i) p).IsHomogeneous n
  simpa only [one_mul] using hp.eval₂ C _ (isHomogeneous_C (Fin 3)) hg

private def descendRescale (u : Rˣ) (A B A' B' : R)
    (he : ambientRescale u (equation R A' B') = C (formFactor u) * equation R A B) :
    CoordinateRing R A' B' →+* CoordinateRing R A B := by
  let f := (Ideal.Quotient.mk (equationIdeal R A B)).comp (ambientRescale u)
  have hf : equationIdeal R A' B' ≤ RingHom.ker f := by
    rw [equationIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale u (equation R A' B')) = 0
    rw [he, Ideal.Quotient.eq_zero_iff_mem]
    exact (equationIdeal R A B).mul_mem_left _ (Ideal.subset_span (Set.mem_singleton _))
  exact Ideal.Quotient.lift _ f (fun _ ha => hf ha)

set_option maxHeartbeats 800000 in
-- The original quotient ring's inverse weights are reduced through the original equation.
private theorem inverse_rescale_equation (u : Rˣ) (A B : R) :
    ambientRescale u⁻¹ (equation R A B) =
      C (formFactor u⁻¹) * equation R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B) := by
  have hA : (↑u⁻¹ : R) ^ 4 * ((u : R) ^ 4 * A) = A := by
    rw [← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]
  have hB : (↑u⁻¹ : R) ^ 6 * ((u : R) ^ 6 * B) = B := by
    rw [← mul_assoc, ← mul_pow, u.inv_mul, one_pow, one_mul]
  have he := ambientRescale_equation u⁻¹ ((u : R) ^ 4 * A) ((u : R) ^ 6 * B)
  rw [hA, hB] at he
  exact he

set_option maxHeartbeats 800000 in
-- Resolving the two actual quotient ring maps requires their full homogeneous coordinate types.
private theorem descendRescale_inverse (u : Rˣ) (A B A' B' : R)
    (he : ambientRescale u (equation R A' B') = C (formFactor u) * equation R A B)
    (hi : ambientRescale u⁻¹ (equation R A B) = C (formFactor u⁻¹) * equation R A' B') :
    (descendRescale u⁻¹ A' B' A B hi).comp (descendRescale u A B A' B' he) = RingHom.id _ := by
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro p
  change Ideal.Quotient.mk (equationIdeal R A' B') (ambientRescale u⁻¹ (ambientRescale u p)) =
    Ideal.Quotient.mk (equationIdeal R A' B') p
  rw [show ambientRescale u⁻¹ (ambientRescale u p) =
    p from RingHom.congr_fun (ambientRescale_inverse u) p]

/-- The actual homogeneous ring isomorphism for a unit change of the original cubic. -/
def coordinateRescale (u : Rˣ) (A B : R) :
    CoordinateRing R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B) ≃+* CoordinateRing R A B := by
  let A' := (u : R) ^ 4 * A
  let B' := (u : R) ^ 6 * B
  let h := ambientRescale_equation u A B
  let h' := inverse_rescale_equation u A B
  refine RingEquiv.ofRingHom (descendRescale u A B A' B' h) (descendRescale u⁻¹ A' B' A B h') ?_ ?_
  · simpa only [inv_inv] using descendRescale_inverse u⁻¹ A' B' A B h' h
  · exact descendRescale_inverse u A B A' B' h h'

private def gradedDescendRescale (u : Rˣ) (A B A' B' : R)
    (he : ambientRescale u (equation R A' B') = C (formFactor u) * equation R A B) :
    grading R A' B' →+*ᵍ grading R A B where
  __ := descendRescale u A B A' B' he
  map_mem {i} {a} ha := by
    obtain ⟨p, hp, hpa⟩ := ha
    change Ideal.Quotient.mk (equationIdeal R A' B') p = a at hpa
    subst a
    exact ⟨ambientRescale u p, ambientRescale_homogeneous u p i hp, rfl⟩

private theorem proj_map_eq_id (A B : R) {f : grading R A B →+*ᵍ grading R A B}
    (h : f = GradedRingHom.id _) (hrel : HomogeneousIdeal.irrelevant (grading R A B) ≤
      (HomogeneousIdeal.irrelevant (grading R A B)).map f) :
    Proj.map f hrel = 𝟙 (projectiveCurve R A B) := by
  subst f
  exact Proj.map_id

private def projectiveRescaleWith (u : Rˣ) (A B A' B' : R)
    (he : ambientRescale u (equation R A' B') = C (formFactor u) * equation R A B)
    (hi : ambientRescale u⁻¹ (equation R A B) = C (formFactor u⁻¹) * equation R A' B') :
    projectiveCurve R A B ≅ projectiveCurve R A' B' := by
  let f := gradedDescendRescale u A B A' B' he
  let g := gradedDescendRescale u⁻¹ A' B' A B hi
  have hl : ∀ a, g (f a) = a := RingHom.congr_fun (descendRescale_inverse u A B A' B' he hi)
  have hr : ∀ a, f (g a) = a := by
    intro a
    have h : (descendRescale u A B A' B' he).comp (descendRescale u⁻¹ A' B' A B hi) =
      RingHom.id _ := by
      simpa only [inv_inv] using descendRescale_inverse u⁻¹ A' B' A B hi he
    exact RingHom.congr_fun h a
  have hf : Function.Surjective f := fun a => ⟨g a, hr a⟩
  have hg : Function.Surjective g := fun a => ⟨f a, hl a⟩
  let hF := WP.Geometry.SurjectiveGradedProj.relevant f hf
  let hG := WP.Geometry.SurjectiveGradedProj.relevant g hg
  have hfg : f.comp g = GradedRingHom.id (grading R A B) := by ext a; exact hr a
  have hgf : g.comp f = GradedRingHom.id (grading R A' B') := by ext a; exact hl a
  refine ⟨Proj.map f hF, Proj.map g hG, ?_, ?_⟩
  · rw [← Proj.map_comp]
    exact proj_map_eq_id A B hfg _
  · rw [← Proj.map_comp]
    exact proj_map_eq_id A' B' hgf _

/-- The genuine projective cubic is equivariant for the weighted unit change. -/
def projectiveRescale (u : Rˣ) (A B : R) :
    projectiveCurve R A B ≅ projectiveCurve R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B) :=
  projectiveRescaleWith u A B _ _ (ambientRescale_equation u A B) (inverse_rescale_equation u A B)

/-- The genuine weighted rescaling is a morphism over the original coefficient scheme. -/
theorem projectiveRescale_toBase (u : Rˣ) (A B : R) :
    (projectiveRescale u A B).hom ≫ toBase R ((u : R) ^ 4 * A) ((u : R) ^ 6 * B) =
      toBase R A B := by
  let A' := (u : R) ^ 4 * A
  let B' := (u : R) ^ 6 * B
  let f := gradedDescendRescale u A B A' B' (ambientRescale_equation u A B)
  have hf : Function.Surjective f := (coordinateRescale u A B).surjective
  let hh := WP.Geometry.SurjectiveGradedProj.relevant f hf
  change Proj.map f hh ≫ toBase R A' B' = toBase R A B
  rw [toBase, ← Category.assoc, WP.AlgebraicGeometry.proj_map_toSpecZero,
    Category.assoc, ← Spec.map_comp, toBase]
  apply congrArg (fun g => Proj.toSpecZero (grading R A B) ≫ Spec.map g)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply Subtype.ext
  change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale u (C r)) =
    Ideal.Quotient.mk (equationIdeal R A B) (C r)
  rw [ambientRescale_C]

private theorem ambientRescale_evaluation (u : Rˣ) :
    (eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R)).comp (ambientRescale u) =
      eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R) := by
  apply MvPolynomial.ringHom_ext
  · intro t
    exact congrArg (eval₂Hom (RingHom.id R) (![0, 1, 0] : Fin 3 → R)) (ambientRescale_C u t)
  · intro i
    rw [RingHom.comp_apply, ambientRescale_X, map_mul, eval₂Hom_C, eval₂Hom_X',
      RingHom.id_apply]
    fin_cases i
    · change (↑u⁻¹ : R) * 0 = 0
      exact mul_zero _
    · change (1 : R) * 1 = 1
      exact one_mul _
    · change ((↑u⁻¹ : R) ^ 3) * 0 = 0
      exact mul_zero _

set_option maxHeartbeats 800000 in
-- The section is compared on its genuine homogeneous marked chart.
/-- The weighted projective change takes the original section to the original section. -/
theorem projectiveRescale_mark {K : Type} [CommRing K] (u : Kˣ) (A B : K) :
    mark K A B ≫ (projectiveRescale u A B).hom =
      mark K ((u : K) ^ 4 * A) ((u : K) ^ 6 * B) := by
  let A' := (u : K) ^ 4 * A
  let B' := (u : K) ^ 6 * B
  let f := gradedDescendRescale u A B A' B' (ambientRescale_equation u A B)
  have hf : Function.Surjective f := (coordinateRescale u A B).surjective
  let h := WP.Geometry.SurjectiveGradedProj.relevant f hf
  change mark K A B ≫ Proj.map f h = mark K A' B'
  have hY : f (variableClass K A' B' 1) = variableClass K A B 1 := by
    change Ideal.Quotient.mk (equationIdeal K A B) (ambientRescale u (X 1)) =
      Ideal.Quotient.mk (equationIdeal K A B) (X 1)
    rw [ambientRescale_X]
    change Ideal.Quotient.mk (equationIdeal K A B) (C (1 : K) * X 1) = _
    rw [map_one, one_mul]
  have hEval (q : CoordinateRing K A' B') :
      markHomogeneousEvaluation K A B (f q) =
        (RingHom.id K) (markHomogeneousEvaluation K A' B' q) := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact RingHom.congr_fun (ambientRescale_evaluation u) p
  have hMark := mark_comp_gradedMap A' B' A B (RingHom.id K) f h hY hEval
  rwa [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at hMark

private theorem ambientRescale_equation_of (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    ambientRescale u (equation R A' B') = C (formFactor u) * equation R A B := by
  subst A'
  subst B'
  exact ambientRescale_equation u A B

private theorem ambientRescale_inverse_equation_of (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    ambientRescale u⁻¹ (equation R A B) = C (formFactor u⁻¹) * equation R A' B' := by
  subst A'
  subst B'
  exact inverse_rescale_equation u A B

/-- The original projective rescaling between the indicated coefficient pairs. -/
def projectiveRescaleOfCoefficients (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    projectiveCurve R A B ≅ projectiveCurve R A' B' :=
  projectiveRescaleWith u A B A' B' (ambientRescale_equation_of u A B A' B' hA hB)
    (ambientRescale_inverse_equation_of u A B A' B' hA hB)

/-- The graded pullback inducing the true weighted projective coordinate change. -/
def projectiveRescaleGradedMap (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    grading R A' B' →+*ᵍ grading R A B :=
  gradedDescendRescale u A B A' B' (ambientRescale_equation_of u A B A' B' hA hB)

theorem projectiveRescaleGradedMap_surjective (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    Function.Surjective (projectiveRescaleGradedMap u A B A' B' hA hB) := by
  subst A'
  subst B'
  exact (coordinateRescale u A B).surjective

theorem projectiveRescaleOfCoefficients_hom (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    (projectiveRescaleOfCoefficients u A B A' B' hA hB).hom =
      Proj.map (projectiveRescaleGradedMap u A B A' B' hA hB)
        (WP.Geometry.SurjectiveGradedProj.relevant _
          (projectiveRescaleGradedMap_surjective u A B A' B' hA hB)) :=
  rfl

theorem projectiveRescaleGradedMap_ground (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') (r : R) :
    projectiveRescaleGradedMap u A B A' B' hA hB (algebraMap R (CoordinateRing R A' B') r) =
      algebraMap R (CoordinateRing R A B) r := by
  change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale u (C r)) =
    Ideal.Quotient.mk (equationIdeal R A B) (C r)
  rw [ambientRescale_C]

private theorem projectiveRescaleGradedMap_variable (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') (i : Fin 3) :
    projectiveRescaleGradedMap u A B A' B' hA hB (variableClass R A' B' i) =
      algebraMap R (CoordinateRing R A B) (coordinateFactor u i) * variableClass R A B i := by
  change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale u (X i)) =
    Ideal.Quotient.mk (equationIdeal R A B) (C (coordinateFactor u i)) *
      Ideal.Quotient.mk (equationIdeal R A B) (X i)
  rw [ambientRescale_X]
  change Ideal.Quotient.mk (equationIdeal R A B) (C (coordinateFactor u i) * X i) = _
  rw [map_mul]

theorem projectiveRescaleGradedMap_X (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    projectiveRescaleGradedMap u A B A' B' hA hB (variableClass R A' B' 0) =
      algebraMap R (CoordinateRing R A B) (↑u⁻¹ : R) * variableClass R A B 0 :=
  projectiveRescaleGradedMap_variable u A B A' B' hA hB 0

theorem projectiveRescaleGradedMap_Y (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    projectiveRescaleGradedMap u A B A' B' hA hB (variableClass R A' B' 1) =
      variableClass R A B 1 := by
  rw [projectiveRescaleGradedMap_variable, show coordinateFactor u 1 = 1 from rfl, map_one, one_mul]

theorem projectiveRescaleGradedMap_Z (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    projectiveRescaleGradedMap u A B A' B' hA hB (variableClass R A' B' 2) =
      algebraMap R (CoordinateRing R A B) ((↑u⁻¹ : R) ^ 3) * variableClass R A B 2 :=
  projectiveRescaleGradedMap_variable u A B A' B' hA hB 2

theorem projectiveRescaleOfCoefficients_toBase (u : Rˣ) (A B A' B' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B') :
    (projectiveRescaleOfCoefficients u A B A' B' hA hB).hom ≫ toBase R A' B' = toBase R A B := by
  subst A'
  subst B'
  exact projectiveRescale_toBase u A B

theorem projectiveRescaleOfCoefficients_mark {K : Type} [CommRing K] (u : Kˣ) (A B A' B' : K)
    (hA : (u : K) ^ 4 * A = A') (hB : (u : K) ^ 6 * B = B') :
    mark K A B ≫ (projectiveRescaleOfCoefficients u A B A' B' hA hB).hom = mark K A' B' := by
  subst A'
  subst B'
  exact projectiveRescale_mark u A B

private theorem proj_map_congr_graded (A B A' B' : R)
    {f g : grading R A' B' →+*ᵍ grading R A B} (h : f = g)
    (hf : HomogeneousIdeal.irrelevant (grading R A B) ≤
      (HomogeneousIdeal.irrelevant (grading R A' B')).map f)
    (hg : HomogeneousIdeal.irrelevant (grading R A B) ≤
      (HomogeneousIdeal.irrelevant (grading R A' B')).map g) :
    Proj.map f hf = Proj.map g hg := by
  subst g
  rfl

theorem projectiveRescaleOfCoefficients_one (A B : R)
    (hA : ((1 : Rˣ) : R) ^ 4 * A = A) (hB : ((1 : Rˣ) : R) ^ 6 * B = B) :
    projectiveRescaleOfCoefficients (1 : Rˣ) A B A B hA hB = Iso.refl _ := by
  let f := gradedDescendRescale (1 : Rˣ) A B A B (ambientRescale_equation_of 1 A B A B hA hB)
  have hf : f = GradedRingHom.id (grading R A B) := by
    ext p
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
    change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale (1 : Rˣ) a) =
      Ideal.Quotient.mk (equationIdeal R A B) a
    exact congrArg (Ideal.Quotient.mk (equationIdeal R A B))
      (RingHom.congr_fun (ambientRescale_one R) a)
  apply Iso.ext
  change Proj.map f _ = 𝟙 _
  exact proj_map_eq_id A B hf _

theorem projectiveRescaleOfCoefficients_comp (u v : Rˣ) (A B A' B' A'' B'' : R)
    (hA : (u : R) ^ 4 * A = A') (hB : (u : R) ^ 6 * B = B')
    (kA : (v : R) ^ 4 * A' = A'') (kB : (v : R) ^ 6 * B' = B'')
    (lA : ((v * u : Rˣ) : R) ^ 4 * A = A'') (lB : ((v * u : Rˣ) : R) ^ 6 * B = B'') :
    projectiveRescaleOfCoefficients u A B A' B' hA hB ≪≫
        projectiveRescaleOfCoefficients v A' B' A'' B'' kA kB =
      projectiveRescaleOfCoefficients (v * u) A B A'' B'' lA lB := by
  let f := gradedDescendRescale u A B A' B' (ambientRescale_equation_of u A B A' B' hA hB)
  let g := projectiveRescaleGradedMap v A' B' A'' B'' kA kB
  let h := projectiveRescaleGradedMap (v * u) A B A'' B'' lA lB
  have he : f.comp g = h := by
    ext p
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective p
    change Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale u (ambientRescale v a)) =
      Ideal.Quotient.mk (equationIdeal R A B) (ambientRescale (v * u) a)
    exact congrArg (Ideal.Quotient.mk (equationIdeal R A B))
      (RingHom.congr_fun (ambientRescale_comp u v) a)
  apply Iso.ext
  change Proj.map f _ ≫ Proj.map g _ = Proj.map h _
  rw [← Proj.map_comp]
  exact proj_map_congr_graded A B A'' B'' he _ _

private abbrev cuspGradedRescale (u : Rˣ) : grading R 0 0 →+*ᵍ grading R 0 0 :=
  projectiveRescaleGradedMap u 0 0 0 0 (mul_zero _) (mul_zero _)

/-- The weighted change acts on the same cuspidal cubic. -/
def cuspidalProjectiveRescale (u : Rˣ) : projectiveCurve R 0 0 ≅ projectiveCurve R 0 0 :=
  projectiveRescaleOfCoefficients u 0 0 0 0 (mul_zero _) (mul_zero _)

theorem cuspidalProjectiveRescale_toBase (u : Rˣ) :
    (cuspidalProjectiveRescale u).hom ≫ toBase R 0 0 = toBase R 0 0 :=
  projectiveRescaleOfCoefficients_toBase u 0 0 0 0 (mul_zero _) (mul_zero _)

theorem cuspidalProjectiveRescale_mark {K : Type} [CommRing K] (u : Kˣ) :
    mark K 0 0 ≫ (cuspidalProjectiveRescale u).hom = mark K 0 0 :=
  projectiveRescaleOfCoefficients_mark u 0 0 0 0 (mul_zero _) (mul_zero _)

private def cuspWitnessEvaluation (u : Rˣ) : CoordinateRing R 0 0 →+* R := by
  let e := eval₂Hom (RingHom.id R) (coordinateFactor u)
  have he : equationIdeal R 0 0 ≤ RingHom.ker e := by
    rw [equationIdeal, Ideal.span_le, Set.singleton_subset_iff]
    change e (equation R 0 0) = 0
    simp [e, equation, coordinateFactor, formFactor]
  exact Ideal.Quotient.lift _ e (fun _ hp => he hp)

private theorem cuspWitnessEvaluation_coordinate (u : Rˣ) (i : Fin 3) :
    cuspWitnessEvaluation u (variableClass R 0 0 i) = coordinateFactor u i := eval₂Hom_X' _ _ _

private theorem cuspWitnessEvaluation_Y (u : Rˣ) :
    cuspWitnessEvaluation u (variableClass R 0 0 1) = 1 :=
  cuspWitnessEvaluation_coordinate u 1

private def cuspWitnessChartEvaluation (u : Rˣ) (s : CoordinateRing R 0 0)
    (hs : cuspWitnessEvaluation u s = 1) : Away (grading R 0 0) s →+* R :=
  (Localization.awayLift (cuspWitnessEvaluation u) s (by rw [hs]; exact isUnit_one)).comp
    (algebraMap _ (Localization.Away s))

private theorem cuspWitnessChartEvaluation_fraction (u : Rˣ) (s : CoordinateRing R 0 0)
    (hs : cuspWitnessEvaluation u s = 1) (hg : s ∈ grading R 0 0 1) (n : ℕ)
    (a : CoordinateRing R 0 0)
    (ha : a ∈ grading R 0 0 (n • (1 : ℕ))) :
    cuspWitnessChartEvaluation u s hs (Away.mk (grading R 0 0) hg n a ha) =
      cuspWitnessEvaluation u a := by
  have hUnit : IsUnit (cuspWitnessEvaluation u s) := by rw [hs]; exact isUnit_one
  change Localization.awayLift (cuspWitnessEvaluation u) s hUnit
    (Localization.mk a ⟨s ^ n, n, rfl⟩) = _
  have h : cuspWitnessEvaluation u s * (1 : R) = 1 := by rw [hs, mul_one]
  simpa only [one_pow, mul_one] using Localization.awayLift_mk (cuspWitnessEvaluation u) s a 1 h n

private def cuspWitness (u : Rˣ) : Spec (CommRingCat.of R) ⟶ projectiveCurve R 0 0 :=
  Spec.map (CommRingCat.ofHom
    (cuspWitnessChartEvaluation u (variableClass R 0 0 1) (cuspWitnessEvaluation_Y u))) ≫
      intoCurve R 0 0 1

private theorem cuspWitnessFromChart (u : Rˣ) (s : CoordinateRing R 0 0)
    (hs : cuspWitnessEvaluation u s = 1) (hg : s ∈ grading R 0 0 1)
    (h : s = variableClass R 0 0 1) :
    Spec.map (CommRingCat.ofHom (cuspWitnessChartEvaluation u s hs)) ≫
      Proj.awayι (grading R 0 0) s hg Nat.zero_lt_one = cuspWitness u := by
  subst s
  rfl

private theorem cuspWitnessEvaluation_rescale (u : Rˣ) (a : CoordinateRing R 0 0) :
    cuspWitnessEvaluation (1 : Rˣ) (cuspGradedRescale u a) =
      cuspWitnessEvaluation u a := by
  let e₁ := eval₂Hom (RingHom.id R) (coordinateFactor (1 : Rˣ))
  let eᵤ := eval₂Hom (RingHom.id R) (coordinateFactor u)
  have h : e₁.comp (ambientRescale u) = eᵤ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, ambientRescale_C]
      exact (eval₂Hom_C _ _ _).trans (eval₂Hom_C _ _ _).symm
    · intro i
      rw [RingHom.comp_apply, ambientRescale_X]
      change e₁ (C (coordinateFactor u i) * X i) = eᵤ (X i)
      dsimp only [e₁, eᵤ]
      rw [map_mul, eval₂Hom_C, eval₂Hom_X', eval₂Hom_X', RingHom.id_apply,
        coordinateFactor_one, mul_one]
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact RingHom.congr_fun h p

private theorem cuspWitness_comp_rescale (u : Rˣ) :
    cuspWitness (1 : Rˣ) ≫ (cuspidalProjectiveRescale u).hom = cuspWitness u := by
  let f := cuspGradedRescale u
  have hf : Function.Surjective f := projectiveRescaleGradedMap_surjective u 0 0 0 0
    (mul_zero _) (mul_zero _)
  let hh := WP.Geometry.SurjectiveGradedProj.relevant f hf
  let y := variableClass R 0 0 1
  have hy : y ∈ grading R 0 0 1 := variableClass_degree_one R 0 0 1
  have hY : f y = y := projectiveRescaleGradedMap_Y u 0 0 0 0 (mul_zero _) (mul_zero _)
  have he : cuspWitnessEvaluation (1 : Rˣ) (f y) = 1 :=
    (cuspWitnessEvaluation_rescale u y).trans (cuspWitnessEvaluation_Y u)
  let e := cuspWitnessChartEvaluation (1 : Rˣ) (f y) he
  have hChart : Spec.map (CommRingCat.ofHom e) ≫
      Proj.awayι (grading R 0 0) (f y) (f.map_mem hy) Nat.zero_lt_one = cuspWitness (1 : Rˣ) :=
    cuspWitnessFromChart 1 (f y) he (f.map_mem hy) hY
  have hRing : e.comp (Away.map f y) =
      cuspWitnessChartEvaluation u y (cuspWitnessEvaluation_Y u) := by
    apply RingHom.ext
    intro q
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grading R 0 0) hy q
    simp only [RingHom.comp_apply, Away.map_mk, e, cuspWitnessChartEvaluation_fraction]
    exact cuspWitnessEvaluation_rescale u p
  change cuspWitness (1 : Rˣ) ≫ Proj.map f hh = cuspWitness u
  rw [← hChart, Category.assoc, Proj.awayι_comp_map, ← Category.assoc, ← Spec.map_comp, cuspWitness]
  exact congrArg (fun p => Spec.map p ≫ intoCurve R 0 0 1) (CommRingCat.hom_ext hRing)

/-- Distinct units give distinct automorphisms of the actual original cuspidal curve. -/
theorem cuspidalProjectiveRescale_injective :
    Function.Injective
      (cuspidalProjectiveRescale : Rˣ → (projectiveCurve R 0 0 ≅ projectiveCurve R 0 0)) := by
  intro u v h
  have hWitness : cuspWitness u = cuspWitness v := calc
    _ = cuspWitness (1 : Rˣ) ≫ (cuspidalProjectiveRescale u).hom :=
      (cuspWitness_comp_rescale u).symm
    _ = cuspWitness (1 : Rˣ) ≫ (cuspidalProjectiveRescale v).hom := by rw [h]
    _ = _ := cuspWitness_comp_rescale v
  let : Mono (intoCurve R 0 0 1) := by
    unfold intoCurve
    infer_instance
  have hAffine := (cancel_mono (intoCurve R 0 0 1)).1 hWitness
  have hEval := Spec.map_injective hAffine
  let x := variableClass R 0 0 0
  let y := variableClass R 0 0 1
  let q := Away.mk (grading R 0 0) (variableClass_degree_one R 0 0 1) 1 x
    (by simpa only [one_nsmul] using variableClass_degree_one R 0 0 0)
  have hv : cuspWitnessChartEvaluation u y (cuspWitnessEvaluation_Y u) q =
      cuspWitnessChartEvaluation v y (cuspWitnessEvaluation_Y v) q := by
    exact congrArg (fun f : CommRingCat.of (chartRing R 0 0 1) ⟶ CommRingCat.of R => f q) hEval
  have hInv : (↑u⁻¹ : R) = ↑v⁻¹ := by
    change coordinateFactor u 0 = coordinateFactor v 0
    simpa only [q, cuspWitnessChartEvaluation_fraction, x, cuspWitnessEvaluation_coordinate]
      using hv
  exact inv_injective (Units.ext hInv)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
