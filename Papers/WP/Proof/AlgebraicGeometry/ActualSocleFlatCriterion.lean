import Papers.WP.Proof.AlgebraicGeometry.ActualSocleQuotientFree

/-! The socle annihilator criterion with arbitrary module rank. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {A B C : Type} [CommRing A] [IsLocalRing A]
    [AddCommGroup B] [AddCommGroup C] [Module A B] [Module A C]
    (x : A) (hm : x ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * x = 0)

include hm hk in
theorem flat_criterion [Module (A ⧸ Ideal.span {x}) B]
    [IsScalarTower A (A ⧸ Ideal.span {x}) B] [Module.Free (A ⧸ Ideal.span {x}) B]
    (p : C →ₗ[A] B) (hp : Function.Surjective p)
    (kernel : ∀ u, p u = 0 → ∃ v, x • v = u)
    (ann : ∀ u, x • u = 0 → p u ∈ IsLocalRing.maximalIdeal A • (⊤ : Submodule A B)) :
    Module.Flat A C := by
  obtain ⟨ι, f, hpf, hker⟩ := free_cover x p hp
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨u, hu⟩ := hpf (p c)
    obtain ⟨z, hz⟩ := kernel (c - f u) (by rw [map_sub, ← LinearMap.comp_apply, hu, sub_self])
    obtain ⟨v, hv⟩ := hpf (p z)
    obtain ⟨w, hw⟩ := kernel (z - f v) (by rw [map_sub, ← LinearMap.comp_apply, hv, sub_self])
    have he := congrArg (x • ·) hw
    rw [smul_smul, hk x hm, zero_smul, smul_sub, hz] at he
    exact ⟨u + x • v, by rw [map_add, map_smul, ← sub_eq_zero.mp he.symm, add_sub_cancel]⟩
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro u hu
    replace hu := LinearMap.mem_ker.mp hu
    change u = 0
    obtain ⟨v, hv⟩ := hker u (by rw [hu, map_zero])
    have ha := ann (f v) (by rw [← map_smul, hv, hu])
    rw [← LinearMap.range_eq_top.mpr hpf, ← Submodule.map_top, ← Submodule.map_smul''] at ha
    obtain ⟨w, hw, he⟩ := ha
    change p (f w) = p (f v) at he
    obtain ⟨z, hz⟩ := hker (v - w) (by rw [map_sub, map_sub, he, sub_self])
    have hw' : x • w = 0 := by
      refine Submodule.smul_induction_on hw ?_ ?_
      · intro a ha b _
        rw [smul_smul, mul_comm, hk a ha, zero_smul]
      · intro a b ha hb
        rw [smul_add, ha, hb, add_zero]
    have ht := congrArg (x • ·) hz
    rw [smul_smul, hk x hm, zero_smul, smul_sub, hw', sub_zero, hv] at ht
    exact ht.symm
  exact Module.Flat.of_linearEquiv (LinearEquiv.ofBijective f ⟨hi, hs⟩).symm

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
