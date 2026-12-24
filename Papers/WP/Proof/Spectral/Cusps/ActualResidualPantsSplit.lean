import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsResidualLowerCount
import Papers.WP.Proof.Spectral.Cusps.ShortPantsResidualProjection
import Papers.WP.Proof.Spectral.Cusps.ActualSpectralSplit

/-! Apply the actual spectral splitting on the open subquarter interval. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section
open Set MeasureTheory Filter Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.RegularizedHeat WP.V5.DenseSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.RawLowSpace WP.V5.Spectral.ActualSmoothL2

open WP.V5.Task2.ShortCurves (residualLengthThreshold residualAnchorConstant)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

theorem actual_short_pants_residual_count_ge_of_type_with_split
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
    (hShort : ∀ c ∈ F, Classes.length Δ c ≤ residualLengthThreshold e)
    (hType : ∀ i, let B := OriginalBD.borderedGeometry Δ F (z i) (hz i) hf hs hd
      B.genus = 0 ∧ B.cusps = 2 ∧ B.boundaries = 1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i)))
    (D : Cusps.CuspAtlas Δ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ)) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ residualPantsCount Δ D hG e := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := ⟨lt_top_iff_ne_top.mpr hf⟩
  exact actual_short_pants_residual_count_ge_of_type Δ hf F hs hd z hz e he heq hShort
    hType hDisj D hG fun lam hlam =>
      Cusps.actual_low_eigenspace_split D hG lam ⟨hlam.1.le, hlam.2⟩

end WP.V5.Spectral.ShortPantsResidual
end

section
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.DenseSpectral.ActualDualEnergy
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Spectral.FilledL2Transfer

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
variable (D : Cusps.CuspAtlas Γ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
local notation "H" => ActualPDE.L2Space Γ
local notation "A" => ActualOperator.laplacian Γ hG
local notation "E" => energy Γ hG
local notation "μ" => OrbitSurface.area Γ

theorem actual_residual_count_ge_trial_finrank_with_split
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (e t η C : ℝ) (ht : 0 < t) (hte : t < e) (he : e < 1 / 4)
    (hη : 0 ≤ η) (hC : 0 ≤ C) (hSmall : 2 * (C * η + η / t) < 1)
    (U : Set (OrbitSurface Γ)) (hU : MeasurableSet U)
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (hV : V ≤ (ActualOperator.laplacian Γ hG).kerᗮ)
    (hTrial : ∀ f ∈ V, E f ≤ ENNReal.ofReal (η * ‖f‖ ^ 2) ∧
      ∀ᵐ p ∂μ, p ∉ U → (f : H) p = 0)
    (hCusp : ∀ u ∈ actualWindowSpace Γ hG t, u ∈ Cusps.cuspidalSubspace D → E u ≠ ⊤ →
      (∫⁻ p in U, ENNReal.ofReal (‖(u : H) p‖ ^ 2) ∂μ) ≤ ENNReal.ofReal C * E u) :
    (Module.finrank ℂ V : ℝ≥0∞) ≤ residualPantsCount Γ D hG e := by
  exact actual_residual_count_ge_trial_finrank Γ D hG hnc
    (fun lam hlam => Cusps.actual_low_eigenspace_split D hG lam ⟨hlam.1.le, hlam.2⟩)
    e t η C ht hte he hη hC hSmall U hU V hV hTrial hCusp

end WP.V5.Spectral.ShortPantsResidual
end
