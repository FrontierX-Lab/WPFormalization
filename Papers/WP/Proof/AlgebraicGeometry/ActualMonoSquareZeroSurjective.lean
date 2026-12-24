import Papers.WP.Proof.AlgebraicGeometry.ActualStableFourMarkedCoverEtaleOnSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleInfinitesimalTest
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.LocalProperties.Basic

/-! A section modulo a square-zero ideal forces an affine monomorphism to be closed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.SmallExtension

variable {A B : Type} [CommRing A] [CommRing B]

private theorem epi_cancel (f : A →+* B) [Mono (Spec.map (CommRingCat.ofHom f))]
    {C : Type} [CommRing C] (g k : B →+* C) (h : g.comp f = k.comp f) : g = k := by
  have he : Spec.map (CommRingCat.ofHom g) = Spec.map (CommRingCat.ofHom k) := by
    apply (cancel_mono (Spec.map (CommRingCat.ofHom f))).mp
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective he)

private theorem lift_modulo (f : A →+* B) [Mono (Spec.map (CommRingCat.ofHom f))]
    (I : Ideal A) (s : B →+* (A ⧸ I)) (h : s.comp f = Ideal.Quotient.mk I) (b : B) :
    ∃ a, b - f a ∈ I.map f := by
  let q := Ideal.Quotient.mk (I.map f)
  let u := Ideal.Quotient.lift I (q.comp f) (fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f ha))
  have hu : (u.comp s).comp f = q.comp f := by
    rw [RingHom.comp_assoc, h]
    rfl
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (s b)
  refine ⟨a, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  change q (b - f a) = 0
  rw [map_sub, sub_eq_zero]
  calc
    q b = u (s b) := DFunLike.congr_fun (epi_cancel f _ _ hu).symm b
    _ = q (f a) := by rw [← ha]; rfl

private theorem mapped_in_range (f : A →+* B) (I : Ideal A) (hI : I ^ 2 = ⊥)
    (h : ∀ b, ∃ a, b - f a ∈ I.map f) (b : B) (hb : b ∈ I.map f) : b ∈ f.range := by
  have hz : I.map f * I.map f = ⊥ := by rw [← pow_two, ← Ideal.map_pow, hI, Ideal.map_bot]
  have hm (x : B) (hy : x ∈ I.map f) (hx : x ∈ f.range) (z : B) :
      z * x ∈ f.range := by
    obtain ⟨a, ha⟩ := h z
    have hn : (z - f a) * x = 0 := by
      exact Ideal.mem_bot.mp (hz ▸ Ideal.mul_mem_mul ha hy)
    rw [sub_mul, sub_eq_zero] at hn
    rw [hn]
    exact f.range.mul_mem (RingHom.mem_range_self _ _) hx
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, _, rfl⟩ := hx
    exact RingHom.mem_range_self _ _
  | zero => exact f.range.zero_mem
  | add x y _ _ hx hy => exact f.range.add_mem hx hy
  | smul z x hx ih => exact hm x hx ih z

/-- No finiteness or Noetherian condition is needed for this step. -/
theorem surjective_of_mono (f : A →+* B) [Mono (Spec.map (CommRingCat.ofHom f))]
    (I : Ideal A) (hI : I ^ 2 = ⊥) (s : B →+* (A ⧸ I))
    (h : s.comp f = Ideal.Quotient.mk I) : Function.Surjective f := by
  intro b
  have hl := lift_modulo f I s h
  obtain ⟨a, ha⟩ := hl b
  obtain ⟨x, hx⟩ := mapped_in_range f I hI hl _ ha
  exact ⟨x + a, by rw [map_add, hx, sub_add_cancel]⟩

end WP.AlgebraicGeometry.SmallExtension
