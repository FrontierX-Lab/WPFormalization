import Papers.WP.Proof.AlgebraicGeometry.ActualSocleAffineThickening

/-! Correction of two lifted affine pencil coordinates across a socle extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.SocleCover
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A] {U V : X.Opens}

abbrev left (U V : X.Opens) := res (show U ⊓ V ≤ U from inf_le_left)
abbrev right (U V : X.Opens) := res (show U ⊓ V ≤ V from inf_le_right)

/-- The linear equation for changing the two coordinates of a pencil. -/
def Solvable (g : Γ(X, U)) (f : Γ(X, V)) : Prop :=
  ∀ z : Γ(X, U ⊓ V), ∃ (a : Γ(X, U)) (b : Γ(X, V)),
    left U V a * right U V f + left U V g * right U V b = z

private theorem correct {R : Type} [CommRing R] (g f a b r c : R)
    (hc : c * c = 0) (h : 1 - g * f = c * r) (he : ∃ w, a * f + g * b - r = c * w) :
    (g + c * a) * (f + c * b) = 1 := by
  obtain ⟨w, hw⟩ := he
  calc
    _ = g * f + c * r + c * (a * f + g * b - r) + (c * c) * (a * b) := by ring
    _ = 1 := by rw [hw, ← mul_assoc c c, hc, zero_mul, zero_mul, add_zero, add_zero, ← h]; ring

variable {e : A} {q : X ⟶ Spec (CommRingCat.of A)}
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))

private abbrev c (q : X ⟶ Spec (CommRingCat.of A)) (e : A) (U : X.Opens) := scalars q U e

include h in
private theorem kernel (hU : IsAffineOpen U) (a : Γ(X, U)) :
    i.app U a = 0 ↔ ∃ z : Γ(X, U), a = c q e U * z := by
  rw [closed_equation q i (Ideal.span {e}) h hU, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  exact Iff.rfl

private theorem res_c (hUV : V ≤ U) :
    res hUV (c q e U) = c q e V := by
  unfold c
  rw [← scalar_res q e, res_res, scalar_res]

include h in
private theorem app_correct (hU : IsAffineOpen U) (g a : Γ(X, U)) :
    i.app U (g + c q e U * a) = i.app U g := by
  rw [map_add, (kernel h hU _).mpr ⟨a, rfl⟩, add_zero]

include h in
/-- Lift reciprocal functions across the prescribed pullback square, keeping both
original functions fixed on the quotient. -/
theorem lift_reciprocal [X.IsSeparated] (hs : e * e = 0)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (g : Γ(Z, i ⁻¹ᵁ U)) (f : Γ(Z, i ⁻¹ᵁ V))
    (hg : left _ _ g * right _ _ f = 1) (hL : Solvable g f) :
    ∃ (G : Γ(X, U)) (F : Γ(X, V)), i.app U G = g ∧ i.app V F = f ∧
      left U V G * right U V F = 1 := by
  let _ : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  obtain ⟨G, hG⟩ := i.app_surjective U hU g
  obtain ⟨F, hF⟩ := i.app_surjective V hV f
  have hD := hU.inf hV
  have he : i.app (U ⊓ V) (1 - left U V G * right U V F) = 0 := by
    rw [map_sub, map_one, map_mul, app_res, app_res, hG, hF]
    exact sub_eq_zero.mpr hg.symm
  obtain ⟨z, hz⟩ := (kernel h hD _).mp he
  obtain ⟨a, b, hab⟩ := hL (i.app (U ⊓ V) z)
  obtain ⟨x, hx⟩ := i.app_surjective U hU a
  obtain ⟨y, hy⟩ := i.app_surjective V hV b
  refine ⟨G + c q e U * x, F + c q e V * y, (app_correct h hU G x).trans hG,
    (app_correct h hV F y).trans hF, ?_⟩
  rw [map_add, map_add, map_mul, map_mul, res_c, res_c]
  apply correct _ _ _ _ z _ _ hz
  · apply (kernel h hD _).mp
    rw [map_sub, map_add, map_mul, map_mul, app_res, app_res, app_res, app_res, hx, hF, hG, hy]
    exact sub_eq_zero.mpr hab
  · unfold c
    rw [← map_mul, hs, map_zero]

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
