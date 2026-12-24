import Papers.WP.Proof.Spectral.Cusps.ActualPantsCuspMass
import Papers.WP.Proof.Spectral.Cusps.CuspidalQuarterTail
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount

/-! Identify the original short-pants cusp integral with the actual
ambient cuspidal quarter-tail integral in (14.15). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.CuspFourier WP.V5.Stage1.RegularizedHeat

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "A" => canonicalArea Γ C
local notation "πQ" => (fun p : Space Γ C => ambientMap Δ F z (Subtype.val p))
local notation "H[" c "]" => Subtype.val ⁻¹' cuspClassRegionAt Γ (Real.arsinh (1/8)) c

include hf hs hd hz in
/-- The exact quarter-area cusp of this cut piece pushes forward to
the original ambient cusp, with the same original restricted area. -/
theorem actual_finiteCut_quarter_cusp_measurePreserving
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1/2) (c : ParabolicCuspClass Γ) :
    MeasurePreserving πQ (Measure.restrict A H[c])
      ((OrbitSurface.area Δ).restrict (cuspClassRegionAt Δ (Real.arsinh (1/8))
        (finiteCutCuspClassMap Δ F z hz c))) := by
  let e := Real.arsinh (1/8)
  let R := cuspClassRegionAt Γ e c
  let S := cuspClassRegionAt Δ e (finiteCutCuspClassMap Δ F z hz c)
  obtain ⟨he, he'⟩ := quarterCuspDepth_pos_le
  have hR : MeasurableSet R := (isOpen_cuspClassRegionAt Γ e c).measurableSet
  have hRi := finiteCut_cusp_region_inside_of_short_cut Δ F z hz hShort e he he' c
  have hRd : R ⊆ imageDomain Γ C := hRi.trans (image_mono subset_closure)
  have h₁ : MeasurePreserving (Subtype.val : Space Γ C → OrbitSurface Γ)
      (Measure.restrict A H[c]) ((OrbitSurface.area Γ).restrict R) := by
    have hm : Measurable (Subtype.val : Space Γ C → OrbitSurface Γ) :=
      continuous_subtype_val.measurable
    refine ⟨hm, ?_⟩
    ext T hT
    rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT), Measure.restrict_apply hT]
    change A (Subtype.val ⁻¹' T ∩ Subtype.val ⁻¹' R) = OrbitSurface.area Γ (T ∩ R)
    rw [← preimage_inter]
    exact finiteCut_area_preimage Δ F z hz hf hs hd (T ∩ R) (inter_subset_right.trans hRd)
  have h₂ : MeasurePreserving (ambientMap Δ F z)
      ((OrbitSurface.area Γ).restrict R) ((OrbitSurface.area Δ).restrict S) := by
    have hm := (ambientMap_continuous Δ F z).measurable
    refine ⟨hm, ?_⟩
    ext T hT
    rw [Measure.map_apply hm hT, Measure.restrict_apply (hm hT), Measure.restrict_apply hT]
    rw [← ambientMap_area_image Δ F z _ ((hm hT).inter hR) (inter_subset_right.trans hRi),
      image_preimage_inter, finiteCutCuspRegion_ambient]
  exact h₂.comp h₁

include hf hs hd in
/-- The actual original cuspidal restriction has zero integral on the
cut piece's quarter-area cusp. The label is the image of its actual
primitive class under the original inclusion. -/
theorem actual_finiteCut_cuspidal_quarter_cusp_integral_zero
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1/2) (c : ParabolicCuspClass Γ)
    (D : Cusps.CuspAtlas Δ) (j : Fin D.count)
    (hj : CuspAtlasCount.cuspClass Δ D j = finiteCutCuspClassMap Δ F z hz c)
    {f : ActualPDE.Surface Δ → ℂ} (hfL2 : MemLp f 2 (ActualPDE.surfaceArea Δ))
    (hcusp : hfL2.toLp f ∈ Cusps.cuspidalSubspace D) :
    (∫ p in H[c], f (πQ p) ∂A) = 0 := by
  have hPres := actual_finiteCut_quarter_cusp_measurePreserving Δ hf F hs hd z hz hShort c
  rw [← hj, CuspAtlasCount.cuspClass, cuspClassRegionAt_mk] at hPres
  let R := cuspRegion Δ (Real.arsinh (1/8)) (D.generator j)
  have hM := hfL2.aestronglyMeasurable.mono_measure
    (Measure.restrict_le_self (s := R) (μ := ActualPDE.surfaceArea Δ))
  have hMap : (∫ p in H[c], f (πQ p) ∂A) =
      ∫ q in R, f q ∂ActualPDE.surfaceArea Δ := by
    symm
    rw [show (ActualPDE.surfaceArea Δ).restrict R = (Measure.restrict A H[c]).map πQ
      from hPres.map_eq.symm]
    apply integral_map hPres.measurable.aemeasurable
    rw [hPres.map_eq]
    exact hM
  rw [hMap]
  exact cuspidal_quarter_tail_integral_zero Δ D j hf hfL2 hcusp

end WP.V5.Spectral.ShortPantsResidual
