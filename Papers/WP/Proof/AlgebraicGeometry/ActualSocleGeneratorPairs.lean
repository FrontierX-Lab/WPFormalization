import Papers.WP.Proof.AlgebraicGeometry.ActualSoclePullbackGeneration

/-! Generation on a fibre product over any separated scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

theorem pair_mem (G : Subalgebra A B) (σ : ℂ →+* A) (hx : x ∈ G) (hy : y ∈ G) (r : P) :
    pair ((ι).comp σ) x y r ∈ G := by
  let f := (algebraMap A G).comp σ
  have he : G.val.toRingHom.comp f = (ι).comp σ :=
    RingHom.ext (fun k => G.val.commutes (σ k))
  have h := pair_comp f ⟨x, hx⟩ ⟨y, hy⟩ G.val.toRingHom
  rw [he] at h
  exact (show pair ((ι).comp σ) x y r =
    G.val (pair f ⟨x, hx⟩ ⟨y, hy⟩ r) from (RingHom.congr_fun h r).symm) ▸
      (pair f ⟨x, hx⟩ ⟨y, hy⟩ r).property

theorem pair_generates [X.IsSeparated] {u : L ⟶ X}
    {v : Spec (CommRingCat.of (closed e)) ⟶ X} (σ : ℂ →+* A)
    (h : IsPullback
      (Spec.map (CommRingCat.ofHom
        (pair ((algebraMap A (closed δ)).comp σ) (reduce δ x) (reduce δ y))))
      (cutProjection B e) u v) : Generates A δ x y := by
  let G := Algebra.adjoin A ({reduce δ x, reduce δ y} : Set (closed δ))
  have hx : reduce δ x ∈ G := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hy : reduce δ y ∈ G := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  apply generates_on_pullback h G (pair_mem _ _ hx hy)
  intro z
  obtain ⟨a, rfl⟩ := reduce_surjective e z
  exact G.algebraMap_mem a

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

theorem Generates.mem (hg : Generates A δ x y) (i : B →ₐ[A] H)
    (G : Subalgebra A (closed (η e))) (hx : reduce (η e) (i x) ∈ G)
    (hy : reduce (η e) (i y) ∈ G) (b : B) : reduce (η e) (i b) ∈ G := by
  let u := (Ideal.Quotient.mkₐ A (Ideal.span {η e})).comp i
  have hu : ∀ z ∈ Ideal.span {δ}, u z = 0 := by
    intro z hz
    apply reduce_eq_zero.mpr
    rw [← i.commutes]
    exact map_dvd i (Ideal.mem_span_singleton.mp hz)
  let l := Ideal.Quotient.liftₐ _ u hu
  have hl : Algebra.adjoin A ({reduce δ x, reduce δ y} : Set (closed δ)) ≤ G.comap l := by
    apply Algebra.adjoin_le
    rintro _ (rfl | h)
    · exact hx
    rcases h with ⟨⟩
    exact hy
  exact hl (show reduce δ b ∈ Algebra.adjoin A ({reduce δ x, reduce δ y} :
    Set (closed δ)) from (show _ = (⊤ : Subalgebra A (closed δ)) from hg).symm ▸ trivial)

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
