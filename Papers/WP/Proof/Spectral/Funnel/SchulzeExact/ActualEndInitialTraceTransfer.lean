import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEndWorldIntegralTransfer
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualMarkedWindowTraceAssembly

/-! The measured full model trace reads the same original localized
Green diagonal that appears in the complete finite partition. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open scoped MatrixGroups UpperHalfPlane NNReal

namespace WP.V5.Spectral.SchulzeExact

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

private theorem original_cyclic_world_saturation
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (V : Set ℍ)
    (hSat : ∀ g : Subgroup.zpowers γ, ∀ x, g • x ∈ V ↔ x ∈ V) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    OrbitSurface.projection H ⁻¹' (OrbitSurface.projection H '' V) = V := by
  intro H
  ext x
  constructor
  · rintro ⟨y,hy,hp⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff H y x).mp hp
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
    let h : Subgroup.zpowers γ := ⟨γ ^ n, Subgroup.zpow_mem_zpowers γ n⟩
    have he : h • y = x := by
      change ((γ ^ n : Γ) : SL(2, ℝ)) • y = x
      rw [Subgroup.coe_zpow,hn]
      exact hg
    exact he ▸ (hSat h y).mpr hy
  · exact fun hx => ⟨x,hx,rfl⟩

private theorem original_cyclic_world_fibres
    (Γ : Subgroup SL(2, ℝ)) (γ : Γ) (V : Set ℍ)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      ∃ g : Subgroup.zpowers γ, g • x = y) :
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
      OrbitSurface.projection H x = OrbitSurface.projection H y := by
  intro H x hx y hy hp
  obtain ⟨g,hg⟩ := hFibre x hx y hy hp
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp g.property
  let h : H := ⟨(γ : SL(2, ℝ)) ^ n, Subgroup.zpow_mem_zpowers (γ : SL(2, ℝ)) n⟩
  apply (OrbitSurface.projection_eq_iff H x y).mpr
  refine ⟨h,?_⟩
  change ((γ : SL(2, ℝ)) ^ n) • x = y
  change ((g : Γ) : SL(2, ℝ)) • x = y at hg
  simpa only [← Subgroup.coe_zpow,hn] using hg

/-- The exact actual end trace at the real initial pair transfers from
the original complete cyclic model to the whole-surface fundamental domain. -/
theorem actual_green_end_initial_trace_transfer
    (s : ℝ≥0) (γ : sourceGroup s) (V : Set ℍ) (hV : IsOpen V)
    (hSat : ∀ g : Subgroup.zpowers γ, ∀ x, g • x ∈ V ↔ x ∈ V)
    (hFibre : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection (sourceGroup s) x = OrbitSurface.projection (sourceGroup s) y →
      ∃ g : Subgroup.zpowers γ, g • x = y)
    (J : OrbitSurface (sourceGroup s) → ℝ)
    (hJ : tsupport J ⊆ OrbitSurface.projection (sourceGroup s) '' V)
    (r w : ℝ) (hr : 1 < r) (hw : 1 < w) :
    let Γ := sourceGroup s
    let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hHΓ : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    letI : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHΓ
    letI : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHΓ
    let d := freeGreenAbelHolomorphicDiagonal (w : ℂ) (r : ℂ)
    let P := originalInitialGreenDifferenceProfile r w d
    let π := OrbitSurface.projection Γ
    let p := OrbitSurface.projection H
    let F (x : ℍ) := ((J (π x) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s r w x -
      originalLocalizedCyclicGreenDiagonal γ P (actualGreenEndCutoffLift V J) x
    ∀ M : OrbitSurface H → ℂ, Integrable M (OrbitSurface.area H) →
      (∀ q ∉ p '' V, M q = 0) →
      (∀ x ∈ V, M (p x) = ((J (π x) ^ 2 : ℝ) : ℂ) *
        (actualGreenInitialRelativeDiagonal s r w x -
          orbitRegularizedGreenDifferenceKernel H P (p x) (p x))) →
      IntegrableOn F (OrbitSurface.fundamentalDomain Γ) ∧
        (∫ x in OrbitSurface.fundamentalDomain Γ,F x) = ∫ q,M q ∂OrbitSurface.area H := by
  intro Γ H hHΓ d P π p F M hM hMOff hRead
  let : DiscreteTopology H := SubgroupLoops.discrete_of_le H Γ hHΓ
  let : IsCancelSMul H ℍ := SubgroupLoops.free_of_le H Γ hHΓ
  have hCont := continuousOn_original_initial_green_abel_profile r w hr hw
  have hD (y : ℍ) := original_localized_cyclic_green_diagonal_at_embedded_lift γ V
    hFibre hSat J r w hr hw d hCont y
  apply actual_end_world_integral_of_cyclic_projection H Γ hHΓ V hV
    (original_cyclic_world_saturation Γ γ V hSat) (original_cyclic_world_fibres Γ γ V hFibre)
    M F hM hMOff
  · intro y hy
    have hJ0 : J (π y) = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hJ h))
    change ((J (π y) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s r w y -
      originalLocalizedCyclicGreenDiagonal γ P (actualGreenEndCutoffLift V J) y = 0
    rw [hJ0,(hD y).2 hy]
    simp
  · intro x hx y hxy
    change π x = π y at hxy
    have hRel : actualGreenInitialRelativeDiagonal s r w y =
        actualGreenInitialRelativeDiagonal s r w x := by
      change orbitRegularizedGreenDifferenceKernel Γ P (π y) (π y) =
        orbitRegularizedGreenDifferenceKernel Γ P (π x) (π x)
      rw [← hxy]
    have hDy : originalLocalizedCyclicGreenDiagonal γ P (actualGreenEndCutoffLift V J) y =
        ((J (π y) ^ 2 : ℝ) : ℂ) * orbitRegularizedGreenDifferenceKernel H P (p x) (p x) :=
      (hD y).1 x hx hxy
    change ((J (π y) ^ 2 : ℝ) : ℂ) * actualGreenInitialRelativeDiagonal s r w y -
      originalLocalizedCyclicGreenDiagonal γ P (actualGreenEndCutoffLift V J) y = M (p x)
    rw [hDy,← hxy,hRel,hRead x hx,mul_sub]

end WP.V5.Spectral.SchulzeExact
