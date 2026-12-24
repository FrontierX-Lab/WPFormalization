import Papers.WP.Proof.AlgebraicGeometry.ActualValuationShorterTorsion

/-! Lifting functions on the closed fibre eliminates torsion in the two-open cokernel. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection

open IsLocalRing


variable {V M N : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [AddCommGroup M] [Module V M] [AddCommGroup N] [Module V N]

theorem shortens_cokernel [Module.IsTorsionFree V N] (δ : M →ₗ[V] N)
    (h : ∀ a ∈ maximalIdeal V, ∀ (u : M) (z : N), δ u = a • z →
      ∃ (w : M) (v : N), w ∈ maximalIdeal V • (⊤ : Submodule V M) ∧
        v - z ∈ maximalIdeal V • (⊤ : Submodule V N) ∧ δ w = a • v) :
    Shortens V (N ⧸ δ.range) := by
  intro a ha ha' x hx
  obtain ⟨z,rfl⟩ := δ.range.mkQ_surjective x
  rw [← map_smul,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,v,hw,hv,he⟩ := h a ha' u z hu
  obtain ⟨t,ht,y,hy⟩ := factor_maximal hv
  obtain ⟨s,hs,c,rfl⟩ := factor_maximal hw
  rw [map_smul] at he
  suffices ∃ b : V, ¬ a ∣ b ∧ b • v ∈ δ.range by
    obtain ⟨b,hb,hm⟩ := this
    refine ⟨b,t,δ.range.mkQ y,hb,ht,?_⟩
    rw [← map_smul,← map_add,← map_smul,← hy,add_sub_cancel,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact hm
  rcases ValuationRing.dvd_total a s with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,mul_smul] at he
    refine ⟨1,fun h => notMem_maximalIdeal.mpr (isUnit_iff_dvd_one.mpr h) ha',k • c,?_⟩
    rw [one_smul,map_smul]
    exact smul_right_injective N ha he
  have hs' : s ≠ 0 := by rintro rfl; rw [zero_mul] at hk; exact ha hk
  rw [hk,mul_smul] at he
  refine ⟨k,?_,c,smul_right_injective N hs' he⟩
  rintro ⟨r,hr⟩
  have eq : a * 1 = a * (s * r) := by rw [mul_one,← mul_assoc,mul_comm a,mul_assoc,← hr,← hk]
  exact notMem_maximalIdeal.mpr isUnit_one
    ((mul_left_cancel₀ ha eq).symm ▸ (maximalIdeal V).mul_mem_right r hs)
end WP.AlgebraicGeometry.MarkedCurves.Clutch.NodalProjection
