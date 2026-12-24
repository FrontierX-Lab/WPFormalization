import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveMark
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-! Naturality of the actual point at infinity on the homogeneous marked chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

namespace WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective

variable {R S : Type} [CommRing R] [CommRing S] (A B : R) (A' B' : S)

private theorem markFromChart (t : CoordinateRing S A' B') (ht₁ : t ∈ grading S A' B' 1)
    (ht : markHomogeneousEvaluation S A' B' t = 1) (h : t = variableClass S A' B' 1) :
    Spec.map (CommRingCat.ofHom (markEvaluationOnChart S A' B' t ht)) ≫
        Proj.awayι (grading S A' B') t ht₁ Nat.zero_lt_one = mark S A' B' := by
  subst t
  rfl

/-- A homogeneous map fixing the chosen marked coordinate and commuting with
its evaluation carries the original infinity section over the coefficient map. -/
theorem mark_comp_gradedMap (r : R →+* S) (f : grading R A B →+*ᵍ grading S A' B')
    (hf : HomogeneousIdeal.irrelevant (grading S A' B') ≤ (HomogeneousIdeal.irrelevant (grading R A B)).map f)
    (hY : f (variableClass R A B 1) = variableClass S A' B' 1)
    (hEval : ∀ c, markHomogeneousEvaluation S A' B' (f c) = r (markHomogeneousEvaluation R A B c)) :
    mark S A' B' ≫ Proj.map f hf = Spec.map (CommRingCat.ofHom r) ≫ mark R A B := by
  let y := variableClass R A B 1
  have hy₁ : y ∈ grading R A B 1 := variableClass_degree_one R A B 1
  have ht : markHomogeneousEvaluation S A' B' (f y) = 1 := by
    rw [hEval]
    simp [y]
  let e := markEvaluationOnChart S A' B' (f y) ht
  have hSection : Spec.map (CommRingCat.ofHom e) ≫
      Proj.awayι (grading S A' B') (f y) (f.map_mem hy₁) Nat.zero_lt_one = mark S A' B' :=
    markFromChart A' B' _ _ _ hY
  have hRing : e.comp (Away.map f y) = r.comp (markChartEvaluation R A B) := by
    apply RingHom.ext
    intro q
    obtain ⟨n, p, hp, rfl⟩ := Away.mk_surjective (grading R A B) hy₁ q
    have hm : markChartEvaluation R A B (Away.mk (grading R A B) hy₁ n p hp) = markHomogeneousEvaluation R A B p :=
      markChartEvaluation_fraction R A B n p hp
    simp only [RingHom.comp_apply, Away.map_mk, e, markEvaluationOnChart_fraction]
    exact (hEval p).trans (congrArg r hm).symm
  rw [← hSection, Category.assoc, Proj.awayι_comp_map, ← Category.assoc, ← Spec.map_comp]
  unfold mark
  rw [← Category.assoc, ← Spec.map_comp]
  exact congrArg (fun g => Spec.map g ≫ intoCurve R A B 1) (CommRingCat.hom_ext hRing)

end WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
