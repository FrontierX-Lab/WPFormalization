import Papers.WP.Proof.AlgebraicGeometry.ActualStablePowerParameterReconstruction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableComplexPrincipalPowerPresentations

/-! Projective presentations on a stable family persist under further scalar changes. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

variable {R D T : Type} [CommRing R] [CommRing D] [CommRing T] {g n r d : ℕ}

local notation "grade" => actualStableLogarithmicSectionAlgebra_grade_arbitraryBase
local notation "C" => actualStableLogarithmicFiniteFrames_arbitraryBase

private theorem moveSpan {A B : Type} [CommRing A] [CommRing B]
    [Algebra T A] [Algebra T B] (P : Submodule T A) (Q : Submodule T B)
    (e : A ≃ₐ[T] B) (he : ∀ x, e x ∈ Q ↔ x ∈ P)
    (u : Fin r → A) (v : Fin r → B) (hv : ∀ i, e (u i) = v i)
    (E : Matrix (Fin r) (Fin r) T)
    (h : Submodule.span T (Set.range u) = P ∧
      ∀ c : Fin r → T, (∑ i, c i • u i) = 0 ↔ E.mulVec c = 0) :
    Submodule.span T (Set.range v) = Q ∧
      ∀ c : Fin r → T, (∑ i, c i • v i) = 0 ↔ E.mulVec c = 0 := by
  have hmap : P.map e.toLinearMap = Q := by
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (he x).mpr hx
    · obtain ⟨x, rfl⟩ := e.surjective y
      exact fun hy => ⟨x, (he x).mp hy, rfl⟩
  constructor
  · rw [← h.1, Submodule.map_span, ← Set.range_comp] at hmap
    exact (congrArg (fun f => Submodule.span T (Set.range f)) (funext hv)).symm.trans hmap
  · intro c
    have heq := e.injective.eq_iff (a := ∑ i, c i • u i) (b := 0)
    simp only [map_sum, map_smul, hv, map_zero] at heq
    exact heq.trans (h.2 c)

private theorem moveSpanOfSquare {A B P Q : Type} [CommRing A] [CommRing B]
    [Algebra T A] [Algebra T B] [CommRing P] [CommRing Q]
    (G : Submodule T A) (H : Submodule T B)
    (e : A ≃ₐ[T] B) (he : ∀ x, e x ∈ H ↔ x ∈ G)
    (p : P →+* A) (q : P →+* Q) (s : Q →+* B)
    (hs : s.comp q = e.toRingEquiv.toRingHom.comp p)
    (u : Fin r → P) (E : Matrix (Fin r) (Fin r) T)
    (h : Submodule.span T (Set.range fun i => p (u i)) = G ∧
      ∀ c : Fin r → T, (∑ i, c i • p (u i)) = 0 ↔ E.mulVec c = 0) :
    Submodule.span T (Set.range fun i => s (q (u i))) = H ∧
      ∀ c : Fin r → T, (∑ i, c i • s (q (u i))) = 0 ↔ E.mulVec c = 0 :=
  moveSpan G H e he _ _ (fun i => (RingHom.congr_fun hs (u i)).symm) E h

variable (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

@[elab_without_expected_type]
private theorem moveAlong
    (A B : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n)
    (e : A ≅ B) (p : ringOf F →+* ringOf A)
    (Z : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (q : ringOf F →+* ringOf Z) (s : ringOf Z →+* ringOf B)
    (hs : s.comp q = (forward e).comp p)
    (u : Fin r → ringOf F)
    (E E' : Matrix (Fin r) (Fin r) T) (hh : E' = E)
    (h : Submodule.span T (Set.range fun i => p (u i)) = grade A (C A) d ∧
      ∀ c : Fin r → T, (∑ i, c i • p (u i)) = 0 ↔ E.mulVec c = 0) :
    Submodule.span T (Set.range fun i => s (q (u i))) = grade B (C B) d ∧
      ∀ c : Fin r → T, (∑ i, c i • s (q (u i))) = 0 ↔ E'.mulVec c = 0 := by
  subst E'
  rw [← marked_map] at hs
  exact moveSpanOfSquare (A := ringOf A) (B := ringOf B) _ _ (marked e)
    (actualStableLogarithmicSectionAlgebra_familyIso_arbitraryBase_mem_grade
      e.inv (C A) (C B) d) p q s hs u E h

variable [Algebra R D]

local notation "t" => Spec.algebraMap R D
local notation "Y" => cartesianStableFamily F t

private theorem composeProjector [Algebra D T] [Algebra R T] [IsScalarTower R D T]
    (E : Matrix (Fin r) (Fin r) R) :
    (E.map (algebraMap R D)).map (algebraMap D T) = E.map (algebraMap R T) := by
  ext i j
  exact (IsScalarTower.algebraMap_apply R D T (E i j)).symm

private theorem furtherTest [Algebra D T]
    (u : Fin r → ringOf F) (E : Matrix (Fin r) (Fin r) R)
    (hu : ActualStablePowerIdempotent F d r u E) :
    Submodule.span T (Set.range fun i => pull Y (Spec.algebraMap D T) (pull F t (u i))) =
      grade (cartesianStableFamily Y (Spec.algebraMap D T))
        (C (cartesianStableFamily Y (Spec.algebraMap D T))) d ∧
    ∀ c : Fin r → T,
      (∑ i, c i • pull Y (Spec.algebraMap D T) (pull F t (u i))) = 0 ↔
        ((E.map (algebraMap R D)).map (algebraMap D T)).mulVec c = 0 := by
  let : Algebra R T := ((algebraMap D T).comp (algebraMap R D)).toAlgebra
  let : IsScalarTower R D T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h : (Spec.algebraMap D T) ≫ t = (Spec.algebraMap R T) := by
    change Spec.map (CommRingCat.ofHom (algebraMap D T)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R D)) = _
    rw [← Spec.map_comp]
    rfl
  have hc : (pull Y (Spec.algebraMap D T)).comp (pull F t) =
      (forward (cartesianStableFamilyDirectToIterated F t
        (Spec.algebraMap D T) (Spec.algebraMap R T) h)).comp
        (pull F (Spec.algebraMap R T)) :=
    pull_comp (S := D) (T := T) F h
  exact moveAlong F (cartesianStableFamily F (Spec.algebraMap R T))
    (cartesianStableFamily Y (Spec.algebraMap D T))
    (cartesianStableFamilyDirectToIterated F t (Spec.algebraMap D T) (Spec.algebraMap R T) h)
    (pull F (Spec.algebraMap R T)) Y (pull F t) (pull Y (Spec.algebraMap D T))
    hc u _ _ (composeProjector (D := D) (T := T) E) (hu.2.2.2 T)

omit [Algebra R D] in
@[elab_without_expected_type]
private theorem packagePresentation
    (G : StableMarkedCurveFamily (Spec (CommRingCat.of D)) g n)
    (p : ringOf F →+* ringOf G)
    (u : Fin r → ringOf F) (E : Matrix (Fin r) (Fin r) D)
    (hE : E * E = E)
    (h : Submodule.span D (Set.range fun i => p (u i)) = grade G (C G) d)
    (ht : ∀ (T : Type) [CommRing T] [Algebra D T],
      Submodule.span T (Set.range fun i => pull G (Spec.algebraMap D T) (p (u i))) =
        grade (cartesianStableFamily G (Spec.algebraMap D T))
          (C (cartesianStableFamily G (Spec.algebraMap D T))) d ∧
      ∀ c : Fin r → T, (∑ i, c i • pull G (Spec.algebraMap D T) (p (u i))) = 0 ↔
        (E.map (algebraMap D T)).mulVec c = 0) :
    ActualStablePowerIdempotent G d r (fun i => p (u i)) E := by
  refine ⟨hE, ?_, h, ?_⟩
  · intro i
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self i)
  intro T _ _
  dsimp only
  exact ht T

/-- Projective presentations persist under every further affine base change. -/
theorem actualStablePowerPresentations_baseChange {m : ℕ}
    (hF : ActualStablePowerPresentations F m) :
    ActualStablePowerPresentations Y m := by
  intro d hd
  obtain ⟨r, u, E, hu⟩ := hF d hd
  refine ⟨r, _, _, packagePresentation F Y (pull F t) u (E.map (algebraMap R D))
    ?_ (hu.2.2.2 D).1 (fun T _ _ => furtherTest F (D := D) (T := T) u E hu)⟩
  rw [← Matrix.map_mul, hu.1]

end WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic
