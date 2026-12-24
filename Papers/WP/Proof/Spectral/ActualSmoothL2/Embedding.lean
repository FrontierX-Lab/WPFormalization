import Papers.WP.Proof.Spectral.ActualSmoothL2.Support

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ActualSmoothL2
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.CriticalTrials Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
variable (Γ:Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The source space consists of the original pointwise C-infinity L2
functions, not a new representative field or an arbitrary spectral model. -/
def sourceSpace : Submodule ℂ (ActualPDE.Surface Γ→ℂ) where
  carrier:=ActualPDE.IsSmoothSquareIntegrable Γ
  zero_mem':=smoothSquareIntegrable_zero Γ
  add_mem' hf hg:=smoothSquareIntegrable_add Γ _ _ hf hg
  smul_mem' c f hf:=smoothSquareIntegrable_smul Γ c f hf

/-- The actual quotient-to-L2 construction is genuinely complex linear. -/
def toActualL2 : sourceSpace Γ→ₗ[ℂ]ActualPDE.L2Space Γ where
  toFun f:=f.property.2.toLp f.val
  map_add' f g:=MemLp.toLp_add f.property.2 g.property.2
  map_smul' c f:=MemLp.toLp_const_smul c f.property.2

/-- No almost-everywhere kernel remains on the original smooth space. -/
theorem toActualL2_injective : Function.Injective (toActualL2 Γ) := by
  intro f g hfg
  apply Subtype.ext
  exact original_smooth_eq_of_ae Γ f.val g.val f.property g.property
    ((MemLp.toLp_eq_toLp_iff f.property.2 g.property.2).mp hfg)

/-- Pulling back a genuinely finite-dimensional actual subspace preserves
finite dimensionality. No paper dimension bound or realization is a field. -/
theorem preimage_finite (V:Submodule ℂ (ActualPDE.L2Space Γ)) [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (V.comap (toActualL2 Γ)) := by
  let F:(V.comap (toActualL2 Γ))→ₗ[ℂ]V:=
    { toFun:=fun f=>⟨toActualL2 Γ f.val,f.property⟩
      map_add':=fun _ _=>Subtype.ext (map_add (toActualL2 Γ) _ _)
      map_smul':=fun _ _=>Subtype.ext (map_smul (toActualL2 Γ) _ _) }
  exact FiniteDimensional.of_injective F (by
    intro f g h
    apply Subtype.ext
    exact toActualL2_injective Γ (congrArg Subtype.val h))
end WP.V5.Spectral.ActualSmoothL2
