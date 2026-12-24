import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalCut

/-! Nonzerodivisors on the original coefficient opens act injectively
on every homogeneous piece and hence on the whole section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Grade" => actualZariskiLinePowerSections O u

variable {Y : Scheme.{0}} {d e : ℕ} (f : Y ⟶ X) (t : actualZariskiLinePowerSections O u e)

private theorem first_mul (s : ⨁ d, Grade d) (n : ℕ) :
    (DirectSum.of Grade e t * s) (e + n) =
      actualZariskiLinePowerSections_mul O u t (s n) := by
  induction s using DirectSum.induction_on with
  | zero =>
      rw [mul_zero, DirectSum.zero_apply, DirectSum.zero_apply]
      exact Subtype.ext (funext fun i => (mul_zero (t.val i)).symm)
  | of i x =>
      rw [actualZariskiLineSectionRing_of_mul_of]
      by_cases hn : i = n
      · subst i
        rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hn),
          DirectSum.of_eq_of_ne _ _ _ (show e + n ≠ e + i by omega)]
        exact Subtype.ext (funext fun j => (mul_zero (t.val j)).symm)
  | add x y hx hy =>
      rw [mul_add, DirectSum.add_apply, hx, hy, DirectSum.add_apply]
      exact Subtype.ext (funext fun i => (mul_add (t.val i) ((x n).val i) ((y n).val i)).symm)

theorem Equation.regular (h : Equation O u f t) : IsLeftRegular (DirectSum.of Grade e t) := by
  intro x y he
  apply DirectSum.ext
  intro n
  have hs := congrArg (fun s : ⨁ d, Grade d => s (e + n)) he
  change (DirectSum.of Grade e t * x) (e + n) = (DirectSum.of Grade e t * y) (e + n) at hs
  rw [first_mul, first_mul] at hs
  apply Subtype.ext
  funext i
  have hc := h.cancel i _ le_rfl
  rw [openCoefficientRestriction_refl, RingHom.id_apply] at hc
  exact hc (congrArg (fun z : Grade (e + n) => z.val i) hs)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
