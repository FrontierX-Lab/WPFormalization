import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleFrame
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! An affine power basis becomes a Laurent basis after inverting the pencil coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift.Laurent

variable {K A T ι : Type} [Field K] [CommRing A] [CommRing T] [Algebra K A] [Algebra K T]
    {g : A} {x : ι → A} (b : Basis (ι × ℕ) K A) (hb : ∀ i n, b (i, n) = x i * g ^ n)

include b hb in
theorem mul_injective (n : ℕ) : Function.Injective (fun a : A => g ^ n * a) := by
  let f := LinearMap.mulLeft K (g ^ n)
  let j (p : ι × ℕ) := (p.1, p.2 + n)
  have hj : Function.Injective j := by
    rintro ⟨i, m⟩ ⟨i', m'⟩ h
    simpa [j] using h
  have h : f ∘ b = b ∘ j := by
    funext p
    change g ^ n * b (p.1, p.2) = b (p.1, p.2 + n)
    rw [hb, hb, pow_add, mul_comm (g ^ n), mul_assoc]
  apply LinearMap.injective_of_linearIndependent b.span_eq (f := f)
  rw [h]
  exact b.linearIndependent.comp j hj

variable (f : A →ₐ[K] T) (u : Tˣ) (hu : f g = u.val)

include b hb in
theorem restriction_injective (hl : letI := f.toRingHom.toAlgebra; IsLocalization.Away g T) :
    Function.Injective f := by
  let _ := f.toRingHom.toAlgebra
  intro a b' h
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers g) T
    (x := a) (y := b')).mp h
  exact mul_injective b hb n hn

include b hb hu in
theorem laurent_basis (hl : letI := f.toRingHom.toAlgebra; IsLocalization.Away g T) :
    ∃ B : Basis (ι × ℤ) K T, ∀ i n, B (i, n) = f (x i) * ↑(u ^ n : Tˣ) := by
  let _ := f.toRingHom.toAlgebra
  let v (p : ι × ℤ) := f (x p.1) * ↑(u ^ p.2 : Tˣ)
  have he (i : ι) (n : ℕ) : f (b (i, n)) = v (i, n) := by
    change _ = f (x i) * ↑(u ^ (n : ℤ) : Tˣ)
    rw [hb, map_mul, map_pow, hu, zpow_natCast, Units.val_pow_eq_pow_val]
  have hs (i : ι) (n m : ℤ) : v (i, n) * ↑(u ^ m : Tˣ) = v (i, n + m) := by
    simp only [v, mul_assoc, zpow_add, Units.val_mul]
  have hlin : LinearIndependent K v := by
    apply linearIndependent_iff_finset_linearIndependent.mpr
    intro S
    let k := S.sup (fun r => (-r.2).toNat)
    have hk (r : S) : 0 ≤ r.val.2 + (k : ℤ) := by
      have : (-r.val.2).toNat ≤ k := Finset.le_sup (f := fun r => (-r.2).toNat) r.property
      omega
    let j (r : S) : ι × ℕ := (r.val.1, (r.val.2 + (k : ℤ)).toNat)
    have hj : Function.Injective j := by
      intro a b h
      apply Subtype.ext
      refine Prod.ext (congrArg (fun x : ι × ℕ => x.1) h) ?_
      have he' : (a.val.2 + (k : ℤ)).toNat = (b.val.2 + (k : ℤ)).toNat := congrArg Prod.snd h
      have := hk a
      have := hk b
      omega
    apply LinearIndependent.of_comp (LinearMap.mulRight K (↑(u ^ (k : ℤ) : Tˣ) : T))
    have h : LinearMap.mulRight K (↑(u ^ (k : ℤ) : Tˣ) : T) ∘ (v ∘ Subtype.val (p := (· ∈ S))) =
        f.toLinearMap ∘ b ∘ j := by
      funext r
      change v (r.val.1, r.val.2) * ↑(u ^ (k : ℤ) : Tˣ) =
        f (b (r.val.1, (r.val.2 + (k : ℤ)).toNat))
      rw [hs, he, Int.toNat_of_nonneg (hk r)]
    rw [h]
    exact (b.linearIndependent.comp j hj).map' f.toLinearMap
      (LinearMap.ker_eq_bot.mpr (restriction_injective b hb f hl))
  have hsp : ⊤ ≤ Submodule.span K (Set.range v) := by
    intro z _
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g z
    change z * f g ^ n = f a at ha
    let m := -(n : ℤ)
    let F := (LinearMap.mulRight K (↑(u ^ m : Tˣ) : T)).comp f.toLinearMap
    have h : ⊤ ≤ (Submodule.span K (Set.range v)).comap F := by
      rw [← b.span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨i, k⟩, rfl⟩
      change f (b (i, k)) * ↑(u ^ m : Tˣ) ∈ Submodule.span K (Set.range v)
      rw [he, hs]
      exact Submodule.subset_span ⟨_, rfl⟩
    have he' : F a = z := by
      change f a * ↑(u ^ (-(n : ℤ)) : Tˣ) = z
      rw [← ha, hu, mul_assoc, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
        ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, mul_one]
    rw [← he']
    exact h (Submodule.mem_top : a ∈ ⊤)
  exact ⟨Basis.mk hlin hsp, fun _ _ => Basis.mk_apply _ _ _⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilLift.Laurent
