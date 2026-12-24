import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCotangentSheetAverage

/-! Averaging preserves any prescribed compatible value on a geometric fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n d N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) (p : Fin n) (u : Cutoff P) (i : Index Y)


variable {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) (v : Model d → ℂ)

theorem scalar_ne_zero : scalarOf a p ≠ 0 := by
  unfold scalarOf
  exact ((markedCotangentTransition _ _ _ _).isUnit.map _).ne_zero

include hx in
theorem sheets_eq :
    sheets R p u i v x = ∑ᶠ t : P.Sheets i u.target x u.support,
      (u.weight t.1.val : ℂ) * v t.1.val / scalarOf (P := P) t.2 p := by
  unfold sheets
  symm
  apply finsum_eq_of_bijective (sheetEquiv R hx u.inside) (Equiv.bijective _)
  intro t
  rw [summand,sheet_scalar]
  rfl

include hx hy in
theorem sheets_transform :
    scalarOf a p * sheets R p u i v x = sheets R p u j v y := by
  rw [sheets_eq R p u hx, sheets_eq R p u hy, mul_finsum]
  symm
  apply finsum_eq_of_bijective (precompose a u) (Equiv.bijective _)
  intro t
  change _ = scalarOf a p * ((u.weight t.1.val : ℂ) * v t.1.val /
    scalarOf (P := P) (i := i) (j := u.target) (x := x) (y := t.1.val) (a ≫ t.2) p)
  rw [scalar_comp,div_mul_eq_div_div,← mul_div_assoc,mul_div_cancel₀ _ (scalar_ne_zero p a)]

include hx in
theorem sheets_preserve (z : ℂ) (h : ∀ t : P.Sheets i u.target x u.support,
    scalarOf (P := P) t.2 p * z = v t.1.val) :
    sheets R p u i v x = (mass R u i x : ℂ) * z := by
  rw [sheets_eq R p u hx,mass_sheets R u hx]
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target x u.support)
  let _ := Fintype.ofEquiv _ (sheetEquiv R hx u.inside).symm
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [← h t, mul_comm (scalarOf (P := P) t.2 p), ← mul_assoc,
    mul_div_cancel_right₀ _ (scalar_ne_zero p t.2)]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
