import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneFiniteResidueDeterminant

/-! Comparing adapted frames of logarithmic powers at a split zero divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {g n d r s m k l : ℕ}
    {F G H : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

/-- A homogeneous equation and its restriction maps in chosen frames at the zeroes. -/
structure Cut (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (l k : ℕ) where
  eqn : ringOf F
  grade : eqn ∈ actualStablePowerPiece F l
  eval : Fin k → ringOf F →ₐ[R] R
  vanishes : ∀ i, eval i eqn = 0

/-- Columns of the section basis adapted to multiplication by the equation. -/
structure Columns (C : Cut F l k) (x : SectionBasis F d r) (m : ℕ) where
  frame : SectionBasis F m (r + k)
  first : ∀ j, frame.val (Fin.castAdd k j) = C.eqn * x.val j
  last : ∀ i j, C.eval i (frame.val (Fin.natAdd r j)) = if i = j then 1 else 0

/-- The equation is transported up to a unit, and each marked frame changes by
a unit. No choice of basis in the spaces of sections enters this relation. -/
structure Transport (C : Cut F l k) (D : Cut G l k) (a : F ≅ G)
    (c : Rˣ) (u : Fin k → Rˣ) : Prop where
  equation : forward a C.eqn = (c : R) • D.eqn
  residue : ∀ i (m : ℕ) (f : ringOf F), f ∈ actualStablePowerPiece F m →
    D.eval i (forward a f) = (u i : R) ^ m * C.eval i f

variable {C : Cut F l k} {D : Cut G l k} {x : SectionBasis F d r}
    {y : SectionBasis G d s} {a : F ≅ G} {c : Rˣ} {u : Fin k → Rˣ}

/-- The determinant contribution of an equation times a basis of lower sections
and lifts of the point frames is independent of the lifts. -/
theorem Transport.factor (h : Transport C D a c u)
    (p : Columns C x m) (q : Columns D y m) :
    p.frame.unit q.frame a = c ^ r * x.unit y a * (∏ i, u i) ^ m := by
  nontriviality R
  obtain rfl := x.length_eq y a
  let L (i : Fin k) := (D.eval i).toLinearMap
  have hz (i : Fin k) (j : Fin r) : L i (q.frame.val (Fin.castAdd k j)) = 0 := by
    change D.eval i _ = _
    rw [q.first, map_mul, D.vanishes, zero_mul]
  have hb (j : Fin r) : ∑ i, p.frame.matrix q.frame a i (Fin.castAdd k j) • q.frame.val i =
      ∑ i, ((c : R) * x.matrix y a i j) • q.frame.val (Fin.castAdd k i) := by
    rw [← p.frame.records q.frame a _, p.first, map_mul, h.equation, x.records y a j,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [q.first, smul_mul_assoc, mul_smul_comm, smul_smul]
  have hd (i j : Fin k) : L i (∑ b,
      p.frame.matrix q.frame a b (Fin.natAdd r j) • q.frame.val b) =
      if i = j then (u i : R) ^ m else 0 := by
    rw [← p.frame.records q.frame a _]
    change D.eval i _ = _
    rw [h.residue i m _ (p.frame.mem _), p.last]
    simp [mul_ite]
  have he := residue_det q.frame.val q.frame.independent L hz q.last
    (p.frame.matrix q.frame a) (x.matrix y a) (c : R) (fun i => (u i : R)) m hb hd
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    Units.coe_prod]
  exact (p.frame.factor_same q.frame a).trans (he.trans (by rw [← x.factor_same]; rfl))

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
