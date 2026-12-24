import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePinch

/-! Dimensions of cokernels of the two local parameters of a split node. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Module Function

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]

theorem double_dimension (u : M →ₗ[K] M) (h : Injective u)
    [Module.Finite K (M ⧸ u.range)] :
    Module.Finite K (M ⧸ (u.comp u).range) ∧
    finrank K (M ⧸ (u.comp u).range) = 2 * finrank K (M ⧸ u.range) := by
  let P := (u.comp u).range
  have le : P ≤ u.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  let p := Submodule.factor le
  let j := u.range.liftQ (P.mkQ.comp u) (by
    rintro _ ⟨x,rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ⟨x,rfl⟩)
  have hj : Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨y,rfl⟩ := u.range.mkQ_surjective z
    change P.mkQ (u y) = 0 at hz
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hz ⊢
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,h hx⟩
  have hp : Surjective p := Submodule.factor_surjective le
  have he : p.ker = j.range := by
    ext z
    obtain ⟨y,rfl⟩ := P.mkQ_surjective z
    rw [LinearMap.mem_ker]
    change u.range.mkQ y = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨u.range.mkQ x,rfl⟩
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := u.range.mkQ_surjective z
      change P.mkQ (u x) = P.mkQ y at hz
      rw [← Submodule.Quotient.mk_eq_zero]
      change p (P.mkQ y) = 0
      rw [← hz]
      change u.range.mkQ (u x) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x,rfl⟩
  have hf := Module.Finite.of_exact (LinearMap.exact_iff.mpr he) hp
  have H := p.finrank_range_add_finrank_ker
  rw [he, LinearMap.range_eq_top.mpr hp, finrank_top,
    ← (LinearEquiv.ofInjective j hj).finrank_eq] at H
  exact ⟨hf,H.symm.trans (two_mul _).symm⟩

theorem equal_squares (u t : M →ₗ[K] M) (h : u.comp u = t.comp t)
    (ht : Injective t) [Module.Finite K (M ⧸ t.range)] :
    Module.Finite K (M ⧸ u.range) ∧ finrank K (M ⧸ u.range) = finrank K (M ⧸ t.range) := by
  have hu : Injective u := by
    intro x y e
    apply ht
    apply ht
    change (t.comp t) x = (t.comp t) y
    rw [← h, LinearMap.comp_apply, e]
    rfl
  have H := double_dimension t ht
  rw [← h] at H
  obtain ⟨_,hd⟩ := H
  have le : (u.comp u).range ≤ u.range := by
    rintro _ ⟨x,rfl⟩
    exact ⟨u x,rfl⟩
  have hf := Module.Finite.of_surjective (Submodule.factor le) (Submodule.factor_surjective le)
  exact ⟨hf,Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (((double_dimension u hu).2).symm.trans hd)⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
