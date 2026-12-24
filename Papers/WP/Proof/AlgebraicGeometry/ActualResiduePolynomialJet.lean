import Papers.WP.Proof.AlgebraicGeometry.ActualValuationCokernelLifting

/-! A residue function on a reduced proper fibre has a polynomial with value zero and slope one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing

open Polynomial

theorem polynomial_jet {V k B : Type} [CommRing V] [Field k] [PerfectField k]
    [CommRing B] [_root_.IsReduced B] [Algebra k B] (ρ : V →+* k)
    (hρ : Function.Surjective ρ) (x : B) (hx : IsIntegral k x) :
    ∃ p : V[X], aeval x (p.map ρ) = 0 ∧ aeval x ((derivative p).map ρ) = 1 := by
  have hs : (minpoly k x).Separable := by
    apply PerfectField.separable_iff_squarefree.mpr
    apply IsRadical.squarefree (minpoly.ne_zero hx)
    rintro n r ⟨a,ha⟩
    refine minpoly.dvd k x (IsNilpotent.eq_zero ⟨n,?_⟩)
    rw [← map_pow,ha,map_mul,minpoly.aeval,zero_mul]
  obtain ⟨a,b,h⟩ := (separable_def _).mp hs
  obtain ⟨p,hp⟩ := Polynomial.map_surjective ρ hρ (b * minpoly k x)
  refine ⟨p,?_,?_⟩
  · rw [hp,map_mul,minpoly.aeval,mul_zero]
  rw [← derivative_map,hp,derivative_mul,map_add,map_mul,minpoly.aeval,mul_zero,zero_add]
  have he := congrArg (aeval x) h
  rw [map_add,map_mul,minpoly.aeval,mul_zero,zero_add,map_one] at he
  exact he

theorem eval₂_difference {V B : Type} [CommRing V] [CommRing B] (φ : V →+* B) (x y : B)
    (p : V[X]) : ∃ e : B, p.eval₂ φ x - p.eval₂ φ y =
      (x - y) * ((derivative p).eval₂ φ x + (x - y) * e) := by
  induction p using Polynomial.induction_on with
  | C a => exact ⟨0,by simp⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u + v,?_⟩
    rw [eval₂_add,eval₂_add,map_add,eval₂_add]
    linear_combination hu + hv
  | monomial n a h =>
    obtain ⟨u,hu⟩ := h
    rw [pow_succ,← mul_assoc]
    refine ⟨u * y - (derivative (C a * X ^ n)).eval₂ φ x,?_⟩
    rw [derivative_mul,derivative_X,mul_one,eval₂_add]
    simp only [eval₂_mul,eval₂_X] at hu ⊢
    linear_combination y * hu
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
