import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneProjectionColumns

/-! An ordered basis on a single determinant open, valid for all affine scalar extensions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Matrix Module Submodule
variable {R T K : Type} [CommRing R] [CommRing T] [Field K] {r : ℕ}

theorem uniform_projected_columns (f : R →+* K) (E : Matrix (Fin r) (Fin r) R)
    (hE : E * E = E) :
    ∃ s : R, f s ≠ 0 ∧ ∃ (m : ℕ) (σ : Fin m → Fin r),
      ∀ (T : Type) [CommRing T] (a : R →+* T), IsUnit (a s) →
      ∀ (V : Type) [AddCommGroup V] [Module T V] (u : Fin r → V),
      (∀ c : Fin r → T, (∑ i, c i • u i) = 0 ↔ (E.map a).mulVec c = 0) →
      LinearIndependent T (u ∘ σ) ∧ Submodule.span T (Set.range (u ∘ σ)) =
        Submodule.span T (Set.range u) := by
  classical
  obtain ⟨j,hj⟩ := splitMatrix_det E f
  let e := (Fintype.equivFin (Active j)).symm
  refine ⟨_,hj,Fintype.card (Active j),fun i => (j (e i).val).2,?_⟩
  intro T _ a ha V _ _ u hu
  have hm : E.map a * E.map a = E.map a := by rw [← Matrix.map_mul, hE]
  have he : IsUnit (splitMatrix (E.map a) j) := by
    rw [← splitMatrix_map, Matrix.isUnit_iff_isUnit_det]
    rw [RingHom.map_det] at ha
    exact ha
  obtain ⟨hi,hv⟩ := projected_columns hm u hu j he
  refine ⟨hi.comp e e.injective, Eq.trans ?_ hv⟩
  exact congrArg (Submodule.span T)
    (e.surjective.range_comp (fun i : Active j => u (j i.val).2))


theorem projected_algebra_basis (f : R →+* K) (E : Matrix (Fin r) (Fin r) R)
    (hE : E * E = E) (A : Type) (u : Fin r → A) :
    ∃ s : R, f s ≠ 0 ∧ ∃ (m : ℕ) (w : Fin m → A),
      ∀ (T : Type) [CommRing T] [Algebra R T], IsUnit (algebraMap R T s) →
      ∀ (V : Type) [CommRing V] [Algebra T V] (p : A → V) (Q : Submodule T V),
        (Submodule.span T (Set.range fun i => p (u i)) = Q ∧
          ∀ c : Fin r → T, (∑ i, c i • p (u i)) = 0 ↔ (E.map (algebraMap R T)).mulVec c = 0) →
        LinearIndependent T (fun i => p (w i)) ∧
          Submodule.span T (Set.range fun i => p (w i)) = Q := by
  obtain ⟨s,hs,m,σ,hσ⟩ := uniform_projected_columns f E hE
  refine ⟨s,hs,m,u ∘ σ,?_⟩
  intro T _ _ ha V _ _ p Q h
  have he := hσ T (algebraMap R T) ha V (fun i => p (u i)) h.2
  exact ⟨he.1,he.2.trans h.1⟩

end WP.AlgebraicGeometry.MarkedCurves.Deligne
