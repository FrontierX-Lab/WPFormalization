import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneJetExtension

/-! Power-section transitions read from actual adapted jets on the section chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace Jets

variable {R : Type} [CommRing R] {g n d : ℕ}
    {F G : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}
    {H J : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g (n + 1)}
    (a : F ≅ G) (b : H ≅ J) (p q : Rˣ)

/-- The first columns are the images of old sections. In the target Cartier chart the
remaining columns have jets of orders zero through d−1. The frame multiplier is w. -/
inductive Adapted : {r s l m : ℕ} → SectionBasis F d r → SectionBasis G d s →
    SectionBasis H d l → SectionBasis J d m → Prop where
  | ofChart {r : ℕ} {x : SectionBasis F d r} {y : SectionBasis G d r}
      {z : SectionBasis H d (r + d)} {v : SectionBasis J d (r + d)}
      {A : Type} [CommRing A] [Algebra R A] (t : A) (ε : A →ₐ[R] R)
      (ht : IsLeftRegular t) (hε : ε t = 0)
      (u w : A) (hu : ε u = p) (hw : ε w = q)
      (ι : ringOf G →ₗ[R] ringOf J) (L : ringOf J →ₗ[R] Q t d)
      (hy : ∀ j, ι (y.val j) = v.val (Fin.castAdd d j))
      (hx : ∀ j, ι (forward a (x.val j)) = forward b (z.val (Fin.castAdd d j)))
      (hz : ∀ j : Fin r, L (v.val (Fin.castAdd d j)) = 0)
      (hk : ∀ j : Fin d, L (v.val (Fin.natAdd r j)) = mk (R := R) t d (t ^ j.val))
      (hf : ∀ j : Fin d, L (forward b (z.val (Fin.natAdd r j))) =
        mk (R := R) t d (w ^ d * (t * u) ^ j.val)) :
      Adapted x y z v

theorem power {r s l m : ℕ} {x : SectionBasis F d r} {y : SectionBasis G d s}
    {z : SectionBasis H d l} {v : SectionBasis J d m}
    (h : Adapted a b p q x y z v) :
    z.unit v b = x.unit y a * (q ^ (d * d) * p ^ order d) := by
  cases h with
  | @ofChart x y z v A _ _ t ε ht hε u w hu hw ι L hy hx hz hk hf =>
    have hc (j : Fin r) : ∑ i, z.matrix v b i (Fin.castAdd d j) • v.val i =
        ∑ i, x.matrix y a i j • v.val (Fin.castAdd d i) := by
      rw [← z.records v b _, ← hx, x.records y a j, map_sum]
      simp only [map_smul, hy]
    have hd (j : Fin d) : L (∑ i, z.matrix v b i (Fin.natAdd r j) • v.val i) =
        mk (R := R) t d (w ^ d * (t * u) ^ j.val) := by
      rw [← z.records v b _, hf]
    have he := adapted t ε v.val (z.matrix v b) ht hε v.independent (x.matrix y a)
      L u (w ^ d) hc hz hk hd
    apply Units.ext
    change z.factor v b = x.factor y a * ((q : R) ^ (d * d) * (p : R) ^ order d)
    rw [SectionBasis.factor_same, SectionBasis.factor_same, he, map_pow, hw, hu, pow_mul]

end Jets

end WP.AlgebraicGeometry.MarkedCurves.Deligne
