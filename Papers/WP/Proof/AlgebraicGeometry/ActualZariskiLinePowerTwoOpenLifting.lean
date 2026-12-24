import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineOpenPowerMultiplication
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenResidueSectionLift
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModulePullbackSections

/-! Division on an actual nonvanishing overlap lifts original sections
modulo multiplication by the original positive section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev Power (d : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ d)
private abbrev R (d : ℕ) {V W : X.Opens} (h : W ≤ V) := openModuleRestriction (Power O u d) h

private abbrev mul {V : X.Opens} {d e : ℕ} (s : Γ(Power O u d, V)) (t : Γ(Power O u e, V)) :=
  actualZariskiLineOpenPowerSection_mul O u s t

private theorem mul_sub {V : X.Opens} {d e : ℕ} (a b : Γ(Power O u d, V))
    (t : Γ(Power O u e, V)) : mul O u (a - b) t = mul O u a t - mul O u b t := by
  apply Subtype.ext
  funext i
  change (a.val i - b.val i) * t.val i = a.val i * t.val i - b.val i * t.val i
  exact sub_mul _ _ _

variable {K : Type} [CommRing K] (q : X ⟶ Spec (CommRingCat.of K))

private abbrev sheaf (d : ℕ) := (affineGroundModuleSheafFunctor q).obj (Power O u d)

set_option maxHeartbeats 2450000 in
-- Divide the actual restriction on the overlap, then glue the two compatible sections.
/-- For every original local section on the first open there is a global section
with that same restriction modulo the original positive section. The overlap
lies in the genuine nonvanishing open and the lower-degree difference is surjective. -/
theorem exists_actualZariskiLinePower_lift_modulo_section
    (hu : ∀ i j, IsUnit (u i j)) {d e : ℕ} (t : actualZariskiLinePowerSections O u e)
    (U : Bool → X.Opens) (hU : iSup U = ⊤)
    (hOverlap : U false ⊓ U true ≤ actualZariskiLinePowerSections_nonvanishing O u t)
    (hd : Function.Surjective (actualTwoOpenDifference (sheaf O u q d) U))
    (w : Γ(Power O u (d + e), U false)) :
    ∃ (z : Γ(Power O u (d + e), ⊤)) (a : Γ(Power O u d, U false)),
      R O u (d + e) le_top z = w + mul O u a (R O u e le_top t) := by
  let V := U false ⊓ U true
  let h₀ : V ≤ U false := inf_le_left
  let h₁ : V ≤ U true := inf_le_right
  let s (W : X.Opens) := R O u e (show W ≤ ⊤ from le_top) t
  have hUnit (i : ι) : IsUnit ((s V).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t hOverlap i
  obtain ⟨c, hc⟩ := (actualZariskiLineOpenPowerSection_mul_right_bijective O u
    (d := d) (s V) hUnit).surjective (R O u (d + e) h₀ w)
  obtain ⟨⟨a, b⟩, hab⟩ := hd c
  change R O u d h₁ b - R O u d h₀ a = c at hab
  have hMatch : mul O u (R O u d h₁ b) (s V) =
      R O u (d + e) h₀ w + mul O u (R O u d h₀ a) (s V) := by
    apply sub_eq_iff_eq_add.mp
    rw [← mul_sub O u, hab]
    exact hc
  have hMul {W : X.Opens} (h : V ≤ W) (v : Γ(Power O u d, W)) :
      R O u (d + e) h (mul O u v (s W)) = mul O u (R O u d h v) (s V) := by
    rw [actualZariskiLineOpenPowerSection_mul_restrict]
    change mul O u (R O u d h v) (R O u e h (R O u e le_top t)) = _
    rw [← openModuleRestriction_trans]
  let v₀ := w + mul O u a (s (U false))
  let v₁ := mul O u b (s (U true))
  have hGlue : actualTwoOpenDifference (sheaf O u q (d + e)) U (v₀, v₁) = 0 := by
    change R O u (d + e) h₁ v₁ - R O u (d + e) h₀ v₀ = 0
    rw [show v₀ = w + mul O u a (s (U false)) from rfl, map_add,
      show v₁ = mul O u b (s (U true)) from rfl, hMul h₁, hMul h₀, hMatch, sub_self]
  obtain ⟨z, hz, _⟩ := exists_topSection_of_actualTwoOpenDifference_zero
    (sheaf O u q (d + e)) U hU hGlue
  exact ⟨z, a, hz⟩

end WP.AlgebraicGeometry.MarkedCurves
