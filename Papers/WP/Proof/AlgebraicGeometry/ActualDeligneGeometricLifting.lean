import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFamilyExtension

/-! Lift arbitrary prescribed fibre sections in each framed grade along an
affine chart with a rational point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

variable {T : Type} [CommRing T]

private theorem change_sum {U V : Type} [CommRing U] [CommRing V] [Algebra R U] [Algebra T V]
    (φ : R →+* T) (σ : U →+* V)
    (hs : ∀ i, σ (algebraMap R U i) = algebraMap T V (φ i))
    (a : Fin r → R) (b : Fin r → T) (x : Fin r → U) (y : Fin r → V)
    (h : ∀ i, σ (x i) = y i) (e : ∀ i, φ (a i) = b i) :
    σ (∑ i, a i • x i) = ∑ i, b i • y i := by
  simp only [map_sum, Algebra.smul_def, map_mul, hs, h, e]

private theorem grade_change {U V : Type} [CommRing U] [CommRing V] [Algebra R U] [Algebra T V]
    (φ : R →+* T) (σ : U →+* V)
    (hs : ∀ i, σ (algebraMap R U i) = algebraMap T V (φ i))
    (P : Submodule R U) (Q : Submodule T V)
    (x : Fin r → U) (y : Fin r → V) (h : ∀ i, σ (x i) = y i)
    (hx : Submodule.span R (Set.range x) = P) (hy : Submodule.span T (Set.range y) = Q) :
    (∀ v ∈ P, σ v ∈ Q) ∧ (Function.Surjective φ → ∀ v ∈ Q, ∃ w ∈ P, σ w = v) := by
  subst P Q
  constructor
  · intro v hv
    obtain ⟨l,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hv
    refine (Submodule.mem_span_range_iff_exists_fun T).mpr ⟨fun i => φ (l i),?_⟩
    exact (change_sum φ σ hs l (fun i => φ (l i)) x y h (fun _ => rfl)).symm
  · intro e v hv
    obtain ⟨l,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun T).mp hv
    choose a ha using fun i => e (l i)
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun R).mpr ⟨a,rfl⟩,
      change_sum φ σ hs a l x y h ha⟩

theorem grade_specialization {G : StableMarkedCurveFamily (Spec (CommRingCat.of T)) g n}
    (φ : R →+* T) (σ : ringOf F →+* ringOf G)
    (hs : ∀ i, σ (algebraMap R (ringOf F) i) = algebraMap T (ringOf G) (φ i))
    {x : SectionBasis F d r} {y : SectionBasis G d r}
    (h : ∀ i, σ (x.val i) = y.val i) :
    (∀ v ∈ actualStablePowerPiece F d, σ v ∈ actualStablePowerPiece G d) ∧
    (Function.Surjective φ → ∀ v ∈ actualStablePowerPiece G d,
      ∃ w ∈ actualStablePowerPiece F d, σ w = v) := by
  exact grade_change (U := ringOf F) (V := ringOf G) φ σ hs
    (actualStablePowerPiece F d) (actualStablePowerPiece G d) x.val y.val h x.span y.span

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
