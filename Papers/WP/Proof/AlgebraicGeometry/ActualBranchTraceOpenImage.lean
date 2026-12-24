import Papers.WP.Proof.AlgebraicGeometry.ActualTwoRationalPointsPinchNodeNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenNodalFibre
/-! Isolating a single pair in a simultaneous normalization criterion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

theorem common_open (i : B →ₐ[K] C) (v : B →ₐ[K] K) (hf : i.toRingHom.Finite)
    (h : ∀ c : C, ∃ a b : B, v a ≠ 0 ∧ i a * c = i b) :
    ∃ s : B, v s ≠ 0 ∧ ∀ c : C, ∃ b : B, i s * c = i b := by
  classical
  let _ : Algebra B C := i.toRingHom.toAlgebra
  let _ : Module.Finite B C := hf
  obtain ⟨n,x,hx⟩ := Module.Finite.exists_fin (R := B) (M := C)
  choose a b ha hb using fun j => h (x j)
  let s := ∏ j, a j
  refine ⟨s, by unfold s; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr (fun j _ => ha j), ?_⟩
  intro c
  have hc : c ∈ Submodule.span B (Set.range x) := by rw [hx]; trivial
  induction hc using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    obtain ⟨t,ht⟩ : a j ∣ s := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
    exact ⟨t * b j,by rw [ht, mul_comm (a j), map_mul, mul_assoc, hb, map_mul]⟩
  | zero => exact ⟨0,by rw [mul_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨b,hb⟩ := hx
    obtain ⟨c,hc⟩ := hy
    exact ⟨b+c, by rw [mul_add,hb,hc,map_add]⟩
  | smul r x _ h =>
    obtain ⟨b,hb⟩ := h
    refine ⟨r*b,?_⟩
    change i s * (i r * x) = _
    rw [mul_left_comm,hb,map_mul]

theorem open_image (i : B →ₐ[K] C) (hi : Injective i) (s : B)
    (h : ∀ c : C, ∃ b : B, i s * c = i b)
    {T : Type} [CommRing T] [Algebra B T] [Algebra C T] [IsLocalization.Away (i s) T]
    (he : ∀ b, algebraMap B T b = algebraMap C T (i b)) :
    IsLocalization.Away s T := by
  apply IsLocalization.Away.mk
  · rw [he]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro t
    obtain ⟨n,c,hc⟩ := IsLocalization.Away.surj (i s) t
    obtain ⟨b,hb⟩ := h c
    exact ⟨n+1,b,by rw [he,pow_succ,← mul_assoc,hc,he,← hb,map_mul,mul_comm]⟩
  · intro a b hab
    rw [he,he] at hab
    obtain ⟨n,hn⟩ := IsLocalization.Away.exists_of_eq (i s) hab
    exact ⟨n,hi (by rw [map_mul,map_mul,map_pow]; exact hn)⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
