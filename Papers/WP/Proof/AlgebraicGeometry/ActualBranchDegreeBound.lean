import Papers.WP.Proof.AlgebraicGeometry.ActualBranchFiniteEvaluations

/-! Geometric fibres of a bounded integral extension in characteristic zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open Polynomial

variable {A D L : Type} [CommRing A] [CommRing D] [Algebra A D] [Field L] [CharZero L]

theorem count_evaluations (d : ℕ)
    (h : ∀ x : D, ∃ p : A[X], p.Monic ∧ p.natDegree ≤ d ∧ aeval x p = 0)
    (g : A →+* L) {I : Type} [Finite I] (φ : I → D →+* L)
    (hg : ∀ i, (φ i).comp (algebraMap A D) = g) (hφ : Function.Injective φ) :
    Nat.card I ≤ d := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let : Algebra A L := g.toAlgebra
  obtain ⟨x, hx⟩ := separating_element φ hφ
  obtain ⟨p, hp, hd, he⟩ := h x
  let S := Finset.univ.image (fun i => φ i x)
  have hs : S.val ⊆ (p.map g).roots := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (show y ∈ S from hy)
    let f : D →ₐ[A] L :=
      { __ := φ i
        commutes' := fun a => DFunLike.congr_fun (hg i) a }
    apply (mem_roots (hp.map g).ne_zero).mpr
    rw [IsRoot.def, eval_map]
    change aeval (f x) p = 0
    rw [aeval_algHom_apply, he, map_zero]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← Finset.card_image_of_injective _ hx]
  exact (card_le_degree_of_subset_roots hs).trans ((hp.natDegree_map g).le.trans hd)

theorem finite_evaluations (d : ℕ)
    (h : ∀ x : D, ∃ p : A[X], p.Monic ∧ p.natDegree ≤ d ∧ aeval x p = 0)
    (g : A →+* L) {I : Type} (φ : I → D →+* L)
    (hg : ∀ i, (φ i).comp (algebraMap A D) = g) (hφ : Function.Injective φ) :
    Finite I := by
  by_contra hi
  have : Infinite I := ⟨hi⟩
  let e : Fin (d + 1) ↪ I := Fin.valEmbedding.trans (Infinite.natEmbedding I)
  have hd := count_evaluations d h g (fun i => φ (e i)) (fun i => hg _) (hφ.comp e.injective)
  rw [Nat.card_fin] at hd
  exact Nat.not_succ_le_self _ hd


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
