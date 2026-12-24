import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFrame

/-! Weighted degree bounds from the two actual power bases. Clearing one common
denominator on the overlap works over arbitrary rings, including Artin rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module WP.AlgebraicGeometry.MarkedCurves.PencilGrad

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.WindowBound

variable {R A D T ι : Type} [CommRing R] [CommRing A] [CommRing D] [CommRing T]
    [Algebra R A] [Algebra R D] [Algebra R T]
    {x : ι → A} {y : ι → D} {g : A} {f : D}
    (b : Basis (ι × ℕ) R D) (hb : ∀ i n, b (i, n) = y i * f ^ n)

include b hb in
theorem shift (z : D) (p : ι × ℕ) (k : ℕ) :
    b.repr (f ^ k * z) (p.1, p.2 + k) = b.repr z p := by
  classical
  have he : (b.coord (p.1, p.2 + k)).comp (LinearMap.mulLeft R (f ^ k)) = b.coord p := by
    apply b.ext
    rintro ⟨i, n⟩
    change b.repr (f ^ k * b (i, n)) (p.1, p.2 + k) = b.repr (b (i, n)) p
    rw [show f ^ k * b (i, n) = b (i, n + k) by
      rw [hb, hb, pow_add, mul_comm (f ^ k), mul_assoc]]
    rcases p with ⟨j, l⟩
    simp [Finsupp.single_apply]
  exact LinearMap.congr_fun he z

variable (L : A →ₐ[R] T) (M : D →ₐ[R] T)

include b hb in
theorem injective (hl : letI := M.toRingHom.toAlgebra; IsLocalization.Away f T) :
    Function.Injective M := by
  let _ := M.toRingHom.toAlgebra
  intro z w h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers f) T
    (x := z) (y := w)).mp h
  change f ^ k * z = f ^ k * w at hk
  apply b.repr.injective
  ext p
  rw [← shift b hb z p k, ← shift b hb w p k, hk]

private theorem expand_one (g f a b : T) (d n m : ℕ) (hle : d + n ≤ m)
    (hg : g * f = 1) (ha : a = g ^ d * b) :
    b * f ^ (m - (d + n)) = f ^ m * (a * g ^ n) := by
  rw [ha, mul_right_comm (g ^ d), ← pow_add]
  have h : f ^ m * g ^ (d + n) = f ^ (m - (d + n)) := by
    conv_lhs =>
      lhs
      rw [← Nat.sub_add_cancel hle, pow_add]
    rw [mul_assoc, ← mul_pow, mul_comm f g, hg, one_pow, mul_one]
  rw [← mul_assoc, h, mul_comm]

variable (a : Basis (ι × ℕ) R A) (ha : ∀ i n, a (i, n) = x i * g ^ n)
    {d : ι → ℕ} (hr : L g * M f = 1) (hx : ∀ i, L (x i) = L g ^ d i * M (y i))

include a ha b hb hr hx in
private theorem clear (z : A) :
    ∃ k : ℕ, ∀ m ≥ k, ∃ w : D, M w = M f ^ m * L z ∧
      ∀ p : ι × ℕ, m < d p.1 + p.2 → b.repr w p = 0 := by
  have hz : z ∈ Submodule.span R (Set.range a) := a.span_eq.symm ▸ Submodule.mem_top
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hz
    refine ⟨d i + n, fun m hm => ⟨b (i, m - (d i + n)), ?_, ?_⟩⟩
    · rw [ha, hb, map_mul, map_mul, map_pow, map_pow]
      exact expand_one _ _ _ _ _ _ _ hm hr (hx i)
    · rintro ⟨j, u⟩ hu
      rw [Basis.repr_self, Finsupp.single_eq_of_ne]
      rintro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      dsimp at hu
      omega
  | zero =>
    refine ⟨0, fun m _ => ⟨0, ?_, ?_⟩⟩ <;> simp
  | add z w _ _ h₁ h₂ =>
    obtain ⟨i, hi⟩ := h₁
    obtain ⟨j, hj⟩ := h₂
    refine ⟨max i j, fun m hm => ?_⟩
    obtain ⟨z', hz', hsz⟩ := hi m (le_trans (le_max_left _ _) hm)
    obtain ⟨w', hw', hsw⟩ := hj m (le_trans (le_max_right _ _) hm)
    refine ⟨z' + w', ?_, fun p hp => ?_⟩
    · rw [map_add, map_add, hz', hw', mul_add]
    · rw [map_add, Finsupp.add_apply, hsz p hp, hsw p hp, add_zero]
  | smul c z _ h =>
    obtain ⟨i, hi⟩ := h
    refine ⟨i, fun m hm => ?_⟩
    obtain ⟨w, hw, hs⟩ := hi m hm
    refine ⟨c • w, ?_, fun p hp => ?_⟩
    · rw [map_smul, map_smul, hw, mul_smul_comm]
    · rw [map_smul, Finsupp.smul_apply, hs p hp, smul_zero]

include a ha b hb hr hx in
theorem bounded (hl : letI := M.toRingHom.toAlgebra; IsLocalization.Away f T)
    (z : A) (w : D) (n : ℕ) (hz : L z = L g ^ n * M w)
    (p : ι × ℕ) (hp : n < d p.1 + p.2) : b.repr w p = 0 := by
  obtain ⟨k, hk⟩ := clear b hb L M a ha hr hx z
  obtain ⟨v, hv, hs⟩ := hk (k + n) (Nat.le_add_right _ _)
  have h : v = f ^ k * w := by
    apply injective b hb M hl
    rw [hv, hz, pow_add, map_mul, map_pow, mul_assoc, ← mul_assoc (M f ^ n),
      ← mul_pow, mul_comm (M f), hr, one_pow, one_mul]
  rw [← shift b hb w p k, ← h]
  exact hs _ (by dsimp; omega)

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.WindowBound
