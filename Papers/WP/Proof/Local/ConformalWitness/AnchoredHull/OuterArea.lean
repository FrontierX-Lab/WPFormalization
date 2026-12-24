import Papers.WP.Proof.Local.CoreCover.CoreHull
import Papers.WP.Proof.Local.ConformalWitness.BadCapAnchor.FiniteAnchor

/-! The original hull nesting and outer-cap area reduction in (X.5).
The geometric outside-hull perimeter estimate remains a premise. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.CoreCover

/-- Hull nesting of actual subgroups viewed in the same universal cover,
then projected by the same ambient surface covering map. -/
theorem actual_projected_core_nested (Γ : SurfaceGroup) {H K : Subgroup PSL2} (hHK : H ≤ K) :
    projection Γ '' coreDomain H ⊆ projection Γ '' coreDomain K :=
  image_mono (coreDomain_mono hHK)

/-- Containment of the actual hull in the outer cap turns the bound on
old area outside the hull into the exact area inequality of (X.5). -/
theorem actual_outer_cap_area_lower (Γ : SurfaceGroup) (Ω Y C : Set (OrbitSurface Γ))
    (hYC : Y ⊆ C) (hC : area Γ C ≠ ⊤) (p : ℝ) (hp : 0 ≤ p)
    (hOut : area Γ (Ω \ Y) ≤ ENNReal.ofReal p) :
    (area Γ Ω).toReal - p ≤ (area Γ C).toReal := by
  have hCover : Ω ⊆ (Ω \ Y) ∪ C := by
    intro x hx
    by_cases hY : x ∈ Y
    · exact Or.inr (hYC hY)
    · exact Or.inl ⟨hx, hY⟩
  have he : area Γ Ω ≤ ENNReal.ofReal p + area Γ C :=
    (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add_left hOut _))
  have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hC⟩) he
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hC, ENNReal.toReal_ofReal hp] at hr
  linarith

end WP.V5.Local.ConformalWitness.AnchoredHull
