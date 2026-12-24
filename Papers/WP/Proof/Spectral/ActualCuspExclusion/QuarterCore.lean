import Papers.WP.Proof.Spectral.ActualCuspExclusion.PhysicalHeight
import Papers.WP.Proof.Geometry.FiniteDeepCuspBoundary
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! The actual complementary compact core for the common height-two cusp cut. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open WP.V5.Spectral.CuspPhysicalArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The literal projection is injective on the half-open physical chart. -/
theorem injOn_actualUnitCuspHeightProjection (P : SL(2, ℝ)) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    InjOn (actualUnitCuspHeightProjection Γ P) (Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ)) := by
  have hM (p : ℝ × ℝ) (hp : p ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ)) :
      P • physicalPoint 0 p ∈ (fun z : ℍ => P • z) '' horoballStrip 1 1 := by
    have hh := physicalPoint_height_re_im p (zero_lt_one.trans hp.2)
    exact ⟨physicalPoint 0 p, ⟨hh.1 ▸ hp.1, hh.2 ▸ hp.2⟩, rfl⟩
  intro p hp q hq he
  have hP := actual_unit_cusp_period_injective Γ P γ hγ hFrame (hM p hp) (hM q hq) he
  exact physicalPoint_injOn 0 (s := Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ))
    (fun _ h => by simpa only [zero_add] using zero_lt_one.trans h.2) hp hq
    ((Homeomorph.smul P : ℍ ≃ₜ ℍ).injective hP)

/-- For a physical height in an actual unit frame the original displacement
cusp uses the corresponding inverse hyperbolic sine cut. -/
theorem actualUnitCuspHeightRegion_eq_cuspClassRegionAt
    (P : SL(2, ℝ)) (γ : primitiveParabolics Γ)
    (hFrame : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (a : ℝ) (ha : 0 < a) :
    actualUnitCuspHeightRegion Γ P (Ioi a) =
      cuspClassRegionAt Γ (Real.arsinh (1 / (2 * a))) (Quotient.mk (parabolicCuspSetoid Γ) γ) := by
  let ε := Real.arsinh (1 / (2 * a))
  have hε : 0 < ε := Real.arsinh_pos_iff.mpr (by positivity)
  have hHeight : |(1 : ℝ)| / (2 * Real.sinh ε) = a := by
    rw [abs_one, show Real.sinh ε = 1 / (2 * a) from Real.sinh_arsinh _]
    field_simp [ha.ne']
  rw [actualUnitCuspHeightRegion_Ioi Γ P a ha, cuspClassRegionAt_mk, cuspRegion,
    ← projection_image_cuspPeriodStrip Γ γ.val P 1 ε one_ne_zero hε hFrame,
    cuspPeriodStrip, hHeight, abs_one]

/-- With one genuine frame per original cusp class, the complement of all
height-two tails is compact in the actual quotient. -/
theorem isCompact_compl_actualUnitCuspHeightTwoRegions
    (hFin : OrbitSurface.area Γ univ ≠ ⊤)
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hg : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) :
    IsCompact (⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 : ℝ)))ᶜ := by
  let ε := Real.arsinh (1 / (2 * (2 : ℝ)))
  have hε : 0 < ε := Real.arsinh_pos_iff.mpr (by norm_num)
  have hEq (c : ParabolicCuspClass Γ) :
      actualUnitCuspHeightRegion Γ (P c) (Ioi (2 : ℝ)) = cuspClassRegionAt Γ ε c :=
    (actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hFrame c) 2 (by norm_num)).trans
      (congrArg (cuspClassRegionAt Γ ε) (hg c))
  simp_rw [hEq, ← parabolicThinPart_eq_cuspClassRegions]
  exact isCompact_deepParabolicTruncation Γ hFin ε hε

end WP.Geometry.HyperbolicCusps
