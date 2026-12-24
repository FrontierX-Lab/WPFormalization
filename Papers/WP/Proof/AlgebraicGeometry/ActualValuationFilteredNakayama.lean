import Papers.WP.Proof.AlgebraicGeometry.ActualValuationKernelProjection

/-! Compare two graded ideals one finite homogeneous component at a time. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open IsLocalRing

variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]

theorem filtered_nakayama {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module V M] [Module V N] [Module.IsTorsionFree V N]
    (f : M →ₗ[V] N) {H I J : Submodule V M} (hH : H.FG)
    (π : M →ₗ[V] M) (hπ : ∀ x, π x ∈ H) (hfix : ∀ x ∈ H, π x = x)
    (hk : ∀ x ∈ H, f x = 0 ↔ x ∈ I) (hji : J ≤ I) (hj : ∀ x ∈ J, π x ∈ J)
    (hr : I ≤ J ⊔ maximalIdeal V • (⊤ : Submodule V M)) :
    H ⊓ I ≤ J := by
  obtain ⟨p, hp, hp', he⟩ := kernel_projection f hH π hπ
  have hp₁ : ∀ x, p x ∈ H ⊓ I := fun x => ⟨hp x, (hk _ (hp x)).mp (hp' x)⟩
  have hp₂ (x) (hx : x ∈ H ⊓ I) : p x = x := by
    rw [he _ ((hk _ (hπ _)).mpr (by rw [hfix x hx.1]; exact hx.2)), hfix _ hx.1]
  have hfg : (H ⊓ I).FG := by
    have h : H.map p = H ⊓ I := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun x _ => hp₁ x) ?_
      exact fun x hx => ⟨x, hx.1, hp₂ x hx⟩
    exact h ▸ hH.map p
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal V) hfg
  · rw [jacobson_eq_maximalIdeal _ bot_ne_top]
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (hr hx.2)
  rw [← hp₂ _ hx, map_add]
  apply Submodule.add_mem_sup
  · rw [he y ((hk _ (hπ y)).mpr (hji (hj y hy)))]
    exact hj y hy
  · have hz' : p z ∈ (maximalIdeal V • (⊤ : Submodule V M)).map p :=
      ⟨z, hz, rfl⟩
    rw [Submodule.map_smul''] at hz'
    have hl : (⊤ : Submodule V M).map p ≤ H ⊓ I :=
      Submodule.map_le_iff_le_comap.mpr fun x _ => hp₁ x
    exact (Submodule.smul_mono le_rfl hl) hz'

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
