import Papers.WP.Proof.Geometry.ActualExpandedBoundaryBand
import Mathlib.Topology.Order.DenselyOrdered

/-! Area controls the actual outer fronts at the limiting radius or height
up to which embedded period cells have been obtained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates

/-- The area bound on the outer angular length persists at first contact. -/
theorem actual_half_band_outer_density_le_at_contact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (R : ℝ) (hR : 0 < R)
    (S : Set (OrbitSurface Γ)) (hFinite : OrbitSurface.area Γ S ≠ ⊤)
    (hBand : ∀ r ∈ Ico 0 R,
      InjOn (OrbitSurface.projection Γ) (axialClosedHalfCollarCell A hA r) ∧
        OrbitSurface.projection Γ '' axialClosedHalfCollarCell A hA r ⊆ S) :
    translationLength A * Real.cosh R ≤
      (OrbitSurface.area Γ S).toReal + translationLength A := by
  let good := {r : ℝ | translationLength A * Real.cosh r ≤
    (OrbitSurface.area Γ S).toReal + translationLength A}
  have hClosed : IsClosed good := isClosed_le
    (continuous_const.mul Real.continuous_cosh) continuous_const
  have hSub : Ico 0 R ⊆ good := by
    intro r hr
    exact actual_embedded_half_band_outer_density_le Γ A hA r hr.1 S hFinite
      (hBand r hr).1 (hBand r hr).2
  have hLimit : R ∈ closure (Ico 0 R) := by
    rw [closure_Ico hR.ne]
    exact ⟨hR.le, le_rfl⟩
  exact closure_minimal hSub hClosed hLimit

end WP.V5.Stage1.FermiCollar

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel

/-- The actual limiting cusp-front width is bounded by the area admitting
the embedded higher cusp period strips. -/
theorem actual_cusp_front_width_le_at_contact
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (w Y : ℝ) (hw : 0 ≤ w) (hY : 0 < Y)
    (S : Set (OrbitSurface Γ)) (hFinite : OrbitSurface.area Γ S ≠ ⊤)
    (hBand : ∀ y > Y,
      InjOn (OrbitSurface.projection Γ) ((Homeomorph.smul P : ℍ ≃ₜ ℍ) '' horoballStrip w y) ∧
        OrbitSurface.projection Γ '' ((Homeomorph.smul P : ℍ ≃ₜ ℍ) '' horoballStrip w y) ⊆ S) :
    w / Y ≤ (OrbitSurface.area Γ S).toReal := by
  let good := {y : ℝ | w ≤ (OrbitSurface.area Γ S).toReal * y}
  have hClosed : IsClosed good := isClosed_le continuous_const
    (continuous_const.mul continuous_id)
  have hSub : Ioi Y ⊆ good := by
    intro y hy
    have hPos := hY.trans hy
    obtain ⟨hEmbed,hIn⟩ := hBand y hy
    have hMass := area_projected_arbitrary_height_period_strip Γ P w y hPos hEmbed
    have hBound : ENNReal.ofReal (w / y) ≤ OrbitSurface.area Γ S :=
      hMass ▸ measure_mono hIn
    have hReal := ENNReal.toReal_mono hFinite hBound
    rw [ENNReal.toReal_ofReal (div_nonneg hw hPos.le)] at hReal
    exact (div_le_iff₀ hPos).mp hReal
  have hLimit : Y ∈ closure (Ioi Y) := by
    rw [closure_Ioi]
    exact Set.self_mem_Ici
  exact (div_le_iff₀ hY).mpr (closure_minimal hSub hClosed hLimit)

end WP.Geometry.HyperbolicCusps
