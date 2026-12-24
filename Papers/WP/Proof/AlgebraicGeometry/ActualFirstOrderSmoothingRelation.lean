import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingTest

/-! Extract a linear functional on the given relations from a local flat lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

variable {A P D T : Type} [CommRing A] [IsLocalRing A]
    [CommRing P] [Algebra A P] [CommRing D] [Algebra A D] [Module.Flat A D]
    [CommRing T] [Algebra P T]

theorem local_relation (x : A) (hx : x ≠ 0)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * x = 0)
    (J : Ideal P) (hJ : algebraMap A P x ∈ J)
    (l : P →ₐ[A] D) (f : D →+* T)
    (hf : ∀ a ∈ IsLocalRing.maximalIdeal A, f (algebraMap A D a) = 0)
    (hl : ∀ a, f (l a) = algebraMap P T a)
    (h : ∀ a ∈ J, l a ∈ (Ideal.span ({x} : Set A)).map (algebraMap A D)) :
    ∃ d : J →ₗ[P] T, d ⟨algebraMap A P x, hJ⟩ = 1 ∧
      ∀ a : J, ∃ z, l a = algebraMap A D x * z ∧ f z = d a := by
  have hd (a : J) : ∃ z, l a = algebraMap A D x * z := by
    have he := h a a.property
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at he
    exact he
  choose u hu using hd
  have hu' (a : J) (z : D) (he : l a = algebraMap A D x * z) : f (u a) = f z := by
    have hm : (IsLocalRing.maximalIdeal A).map (algebraMap A D) ≤ RingHom.ker f :=
      Ideal.map_le_iff_le_comap.mpr (fun b hb => hf b hb)
    rw [← sub_eq_zero, ← map_sub]
    apply hm
    rw [SocleCover.socle_equation _ (show (algebraMap A D).Flat from
      (RingHom.flat_algebraMap_iff).mpr inferInstance) x hx hk, mul_sub, ← hu, he, sub_self]
  let d : J →ₗ[P] T :=
    { toFun := fun a => f (u a)
      map_add' := by
        intro a b
        rw [← map_add f]
        exact hu' _ _ (by rw [Submodule.coe_add, map_add, hu, hu, mul_add])
      map_smul' := by
        intro a b
        change f (u (a • b)) = a • f (u b)
        rw [Algebra.smul_def, ← hl, ← map_mul]
        apply hu'
        change l (a * b.val) = _
        rw [map_mul, hu, mul_left_comm] }
  exact ⟨d, (hu' _ 1 (by rw [mul_one]; exact l.commutes _)).trans (map_one f),
    fun a => ⟨u a, hu a, rfl⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
