import Papers.WP.Proof.AlgebraicGeometry.ActualPencilDualRestrictions

/-! Exact first-order equations for the inverse pair and a primitive generator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.AlgebraicGeometry.CurveGenus
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation

open TrivSqZeroExt
open scoped DualNumber
variable {K : Type} [Field K] {X Y : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ Spec (CommRingCat.of K[ε])}
    {j : Y ⟶ X} (H : IsPullback j p q (Spec.map (CommRingCat.ofHom (algebraMap K K[ε]))))

open WP.AlgebraicGeometry.MarkedCurves.SocleCover
variable {U V : X.Opens} (hu : IsAffineOpen U)

def coeff {A : Type} [CommRing A] (x y : A) : A[ε] := ⟨x,y⟩

theorem jet_inverse {x y : Γ(X, U)} (h : x * y = 1) (a b : Γ(X, U)) :
    jet H hu x a * jet H hu y b = 1 ↔ a = x ^ 2 * -b := by
  unfold jet
  rw [← map_mul, ← (expand H hu).map_one, (expand H hu).injective.eq_iff]
  have e : coeff x a * coeff y b = 1 ↔ x * b + a * y = 0 := by
    constructor
    · intro k
      have t := congrArg TrivSqZeroExt.snd k
      rw [DualNumber.snd_mul] at t
      exact t
    · intro k
      apply TrivSqZeroExt.ext
      · rw [fst_mul]; exact h
      · rw [DualNumber.snd_mul]; exact k
  refine e.trans ?_
  constructor
  · intro k
    linear_combination x * k - a * h
  · rintro rfl
    linear_combination -(x * b) * h

theorem jet_match (n : ℕ) (g x y a u v : Γ(X, U)) (h : x = g ^ n * y) :
    jet H hu x u = jet H hu g a ^ n * jet H hu y v ↔
      u - g ^ n * v = (n : Γ(X, U)) * g ^ n.pred * y * a := by
  unfold jet
  rw [← map_pow, ← map_mul, (expand H hu).injective.eq_iff]
  have hs : snd (coeff g a ^ n * coeff y v) =
      g ^ n * v + (n : Γ(X, U)) * g ^ n.pred * y * a := by
    rw [DualNumber.snd_mul, fst_pow, snd_pow, nsmul_eq_mul, smul_eq_mul]
    change g ^ n * v + (n : Γ(X, U)) * (g ^ n.pred * a) * y = _
    ring
  rw [sub_eq_iff_eq_add, add_comm _ (g ^ n * v), ← hs]
  exact ⟨fun t => congrArg TrivSqZeroExt.snd t, fun t =>
    TrivSqZeroExt.ext (by rw [fst_mul, fst_pow]; exact h) t⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Variation
