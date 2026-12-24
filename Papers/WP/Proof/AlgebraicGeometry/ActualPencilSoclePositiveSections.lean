import Papers.WP.Proof.AlgebraicGeometry.ActualPencilPositiveDifference

/-! Primitive sections lift together with the pencil. Their coordinates continue
to satisfy the same homogeneous transition equations with the lifted ratio. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves.SocleCover
open WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X Z : Scheme.{0}} {A : Type} [CommRing A]

private theorem adjust {B : Type} [CommRing B] (x y g a b c z : B)
    (hc : c * c = 0) (hz : x - g * y = c * z)
    (he : ∃ w, g * b - a - z = c * w) : x + c * a = g * (y + c * b) := by
  obtain ⟨w, hw⟩ := he
  have h : c * (g * b - a - z) = 0 := by rw [hw, ← mul_assoc c c, hc, zero_mul]
  linear_combination hz - h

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

include h in
private theorem app_correct {U : X.Opens} (hU : IsAffineOpen U) (g a : Γ(X, U)) :
    i.app U (g + c q e U * a) = i.app U g := by
  rw [map_add, (kernel h hU _).mpr ⟨a, rfl⟩, add_zero]

include h hs in
private theorem lift_pair [X.IsSeparated] {U V : X.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) (G : Γ(X, U)) (n : ℕ)
    (hL : Difference (i.app U G) (i ⁻¹ᵁ V) n)
    (x : Γ(Z, i ⁻¹ᵁ U)) (y : Γ(Z, i ⁻¹ᵁ V)) (hx : Matches (i.app U G) n x y) :
    ∃ (a : Γ(X, U)) (b : Γ(X, V)), i.app U a = x ∧ i.app V b = y ∧ Matches G n a b := by
  let _ : IsClosedImmersion i := MorphismProperty.of_isPullback h.flip (cut_closed e)
  obtain ⟨a, ha⟩ := i.app_surjective U hU x
  obtain ⟨b, hb⟩ := i.app_surjective V hV y
  have hD := hU.inf hV
  have he : i.app (U ⊓ V) (left U V a - left U V G ^ n * right U V b) = 0 := by
    rw [map_sub, map_mul, map_pow, app_res, app_res, app_res, ha, hb]
    exact sub_eq_zero.mpr hx
  obtain ⟨z, hz⟩ := (kernel h hD _).mp he
  obtain ⟨α, β, hab⟩ := hL (i.app (U ⊓ V) z)
  obtain ⟨u, hu⟩ := i.app_surjective U hU α
  obtain ⟨v, hv⟩ := i.app_surjective V hV β
  refine ⟨a + c q e U * u, b + c q e V * v, (app_correct h hU a u).trans ha,
    (app_correct h hV b v).trans hb, ?_⟩
  unfold Matches
  rw [map_add, map_add, map_mul, map_mul, res_c, res_c]
  apply adjust _ _ _ _ _ _ z _ hz
  · apply (kernel h hD _).mp
    rw [map_sub, map_sub, map_mul, map_pow, app_res, app_res, app_res, hu, hv]
    exact sub_eq_zero.mpr hab
  · unfold c
    rw [← map_mul, hs, map_zero]

include h hs in
/-- Any chosen homogeneous section in positive degree lifts across the prescribed
small extension, relative to any compatible lift of the pencil. -/
theorem lift_matches [X.IsSeparated] {P : Coordinates Z} {Q : Coordinates X}
    (hl : Lifts i P Q) (hL : Difference P.g P.V 1) (n : ℕ) (hn : 0 < n)
    (x : Γ(Z, P.U)) (y : Γ(Z, P.V)) (hx : Matches P.g n x y) :
    ∃ (a : Γ(X, Q.U)) (b : Γ(X, Q.V)),
      i.appLE Q.U P.U hl.opensU.ge a = x ∧ i.appLE Q.V P.V hl.opensV.ge b = y ∧
        Matches Q.g n a b := by
  obtain ⟨U, V, g, f, _, _, _, _, _, hr⟩ := P
  obtain ⟨hu, hv, hg, _⟩ := hl
  change i ⁻¹ᵁ Q.U = U at hu
  change i ⁻¹ᵁ Q.V = V at hv
  subst U V
  change i.appLE Q.U _ le_rfl Q.g = g at hg
  rw [i.appLE_eq_app] at hg
  have hL' : Difference (i.app Q.U Q.g) (i ⁻¹ᵁ Q.V) n := by
    rw [hg]
    exact hL.positive hr n hn
  have hx' : Matches (i.app Q.U Q.g) n x y := by rw [hg]; exact hx
  obtain ⟨a, b, ha, hb, hab⟩ := lift_pair hs h Q.affineU Q.affineV Q.g n hL' x y hx'
  exact ⟨a, b, (ConcreteCategory.congr_hom (i.appLE_eq_app (U := Q.U)) a).trans ha,
    (ConcreteCategory.congr_hom (i.appLE_eq_app (U := Q.V)) b).trans hb, hab⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
