import Papers.WP.Proof.Local.TightFillingDiscs

/-! The filling kernel is killed by any homomorphism trivial on all meridians. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut.TightFill
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.BorderedSource
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "π₀" => OrbitSurface.projection Γ

variable {G : Type*} [Group G]

theorem kills (z : ℍ) (φ : Γ →* G) (hφ : ∀ b : primitiveParabolics Γ, φ b.val = 1)
    (c : ParabolicCuspClass Γ) :
    Kills (oldInclusion Γ) (φ.op.comp (Loops.fundamentalGroupEquiv Γ z).toMonoidHom)
      (disc Γ c) := by
  obtain ⟨b,rfl⟩ := Quotient.exists_rep c
  intro y p a ha
  let e : π₀ ⁻¹' {π₀ z} := ⟨z, rfl⟩
  let v := (Loops.projection_isQuotientCoveringMap Γ).isCoveringMap.monodromy
    (Path.Homotopic.Quotient.mk p).symm e
  change φ.op (Loops.fiberFundamentalGroupEquiv Γ e (shift p _)) = 1
  rw [moved]
  apply MulOpposite.unop_injective
  obtain ⟨k,n,h⟩ := local_power Γ v a b ha
  change φ (Loops.fiberFundamentalGroupEquiv Γ v (Path.Homotopic.Quotient.mk a)).unop = 1
  rw [h, map_mul, map_mul, map_inv, map_zpow, hφ, one_zpow, mul_one, mul_inv_cancel]

theorem kernel [Finite (ParabolicCuspClass Γ)] (z : ℍ) (φ : Γ →* G)
    (hφ : ∀ b : primitiveParabolics Γ, φ b.val = 1) (d : Γ)
    (h : FundamentalGroup.map (oldInclusion Γ) (π₀ z)
      ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d)) = 1) : φ d = 1 := by
  obtain ⟨F, he⟩ := extend_filled Γ _ _ (kills Γ z φ hφ)
  have hq := he ((Loops.fundamentalGroupEquiv Γ z).symm (MulOpposite.op d))
  rw [h, map_one, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply] at hq
  exact congrArg MulOpposite.unop hq.symm

end WP.V5.GenuineChildCut.TightFill
