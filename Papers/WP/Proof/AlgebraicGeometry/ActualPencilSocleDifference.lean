import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSoclePositiveSections

/-! Positive-power cocycle surjectivity survives every square-zero base extension.
The two corrections below take place on the given affine cover itself. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.SocleCover
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A]

private theorem adjust {B : Type} [CommRing B] (x y g a b c z w t : B)
    (hc : c * c = 0) (hz : z - (g * y - x) = c * w)
    (ht : w - (g * b - a) = c * t) :
    g * (y + c * b) - (x + c * a) = z := by
  have h : c * (w - (g * b - a)) = 0 := by rw [ht, ← mul_assoc c c, hc, zero_mul]
  linear_combination -hz - h

variable {e : A} (hs : e * e = 0) {q : X ⟶ Spec (CommRingCat.of A)}
    {i : Z ⟶ X} {r : Z ⟶ Spec (CommRingCat.of (A ⧸ Ideal.span {e}))}
    (h : IsPullback i r q (cut e))

private abbrev c (q : X ⟶ Spec (CommRingCat.of A)) (e : A) (U : X.Opens) := scalars q U e

include h in
private theorem kernel {U : X.Opens} (hU : IsAffineOpen U) (a : Γ(X, U)) :
    i.app U a = 0 ↔ ∃ z : Γ(X, U), a = c q e U * z := by
  rw [closed_equation q i (Ideal.span {e}) h hU, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton]
  exact Iff.rfl

private theorem res_c {U V : X.Opens} (hUV : V ≤ U) :
    res hUV (c q e U) = c q e V := by
  unfold c
  rw [← scalar_res q e, res_res, scalar_res]

include h hs in
private theorem difference' [X.IsSeparated] {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (G : Γ(X, U)) (n : ℕ)
    (hL : Difference (i.app U G) (i ⁻¹ᵁ V) n) :
    Difference G V n := by
  let _ : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  have hD := hU.inf hV
  have step (z : Γ(X, U ⊓ V)) :
      ∃ (a : Γ(X, U)) (b : Γ(X, V)) (w : Γ(X, U ⊓ V)),
        z - (left U V G ^ n * right U V b - left U V a) = c q e (U ⊓ V) * w := by
    obtain ⟨α, β, hab⟩ := hL (i.app (U ⊓ V) z)
    obtain ⟨u, hu⟩ := i.app_surjective U hU α
    obtain ⟨v, hv⟩ := i.app_surjective V hV β
    refine ⟨u, v, (kernel h hD _).mp ?_⟩
    rw [map_sub, map_sub, map_mul, map_pow, app_res, app_res, app_res, hu, hv]
    exact sub_eq_zero.mpr hab.symm
  intro z
  obtain ⟨x, y, w, hw⟩ := step z
  obtain ⟨a, b, t, ht⟩ := step w
  refine ⟨x + c q e U * a, y + c q e V * b, ?_⟩
  rw [map_add, map_add, map_mul, map_mul, res_c, res_c]
  apply adjust _ _ _ _ _ _ z w t _ hw ht
  unfold c
  rw [← map_mul, hs, map_zero]

include h hs in
/-- The same twist on the lifted pencil has vanishing overlap obstruction. -/
theorem lift_difference [X.IsSeparated] {P : Coordinates Z} {Q : Coordinates X}
    (hl : Lifts i P Q) {n : ℕ} (hL : Difference P.g P.V n) : Difference Q.g Q.V n := by
  obtain ⟨U, V, g, f, _, _, _, _, _, _⟩ := P
  obtain ⟨hu, hv, hg, _⟩ := hl
  change i ⁻¹ᵁ Q.U = U at hu
  change i ⁻¹ᵁ Q.V = V at hv
  subst U V
  change i.appLE Q.U _ le_rfl Q.g = g at hg
  rw [i.appLE_eq_app] at hg
  apply difference' hs h Q.affineU Q.affineV
  rw [hg]
  exact hL

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
