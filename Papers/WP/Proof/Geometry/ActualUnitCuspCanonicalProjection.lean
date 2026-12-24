import Papers.WP.Proof.Geometry.ActualUnitCuspSwathTransport

/-! Canonical agreement of the actual local and measurable vertical
projection constructions on the same original physical quotient. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual closed unit-cusp core and its canonical nearest-point
rule determine the vertical projection on the physical quotient. -/
def IsUnitCuspProjector (T : OrbitSurface Γ → OrbitSurface Γ) : Prop :=
  (∀ x, x ∈ range T ↔ ∀ c : ParabolicCuspClass Γ, x ∉ cuspClassRegionAt Γ unitCuspCut c) ∧
  (∀ x y, y ∈ range T → dist x (T x) ≤ dist x y ∧
    (dist x y = dist x (T x) → y = T x))

theorem actual_unit_cusp_projector_spec
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2,ℝ)) (T : OrbitSurface Γ → OrbitSurface Γ)
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1)
    (hVert : ∀ c z, z ∈ horoballStrip 1 1 →
      T (OrbitSurface.projection Γ (P c • z)) = physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re)
    (hId : ∀ x, (∀ c, x ∉ OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)) →
      T x = x)
    (hRange : range T = (⋃ c, OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1))ᶜ) :
    IsUnitCuspProjector Γ T :=
  ⟨actual_unit_cusp_range_iff Γ g P T hClass hFrame hRange,
    actual_unit_cusp_projection_nearest_unique Γ g P T hFrame hVert hId hRange⟩

/-- Every realization of the actual projection has the same point map
and thus gives the same projected area and compact metric-area windows. -/
theorem actual_unit_cusp_projector_unique
    (T U : OrbitSurface Γ → OrbitSurface Γ)
    (hT : IsUnitCuspProjector Γ T) (hU : IsUnitCuspProjector Γ U) :
    T = U := by
  funext x
  have hTk : T x ∈ range U := (hU.1 _).mpr ((hT.1 _).mp (mem_range_self x))
  have hUk : U x ∈ range T := (hT.1 _).mpr ((hU.1 _).mp (mem_range_self x))
  exact (hT.2 x (U x) hUk).2
    (le_antisymm (hU.2 x (T x) hTk).1 (hT.2 x (U x) hUk).1) |>.symm

end WP.V5.Spectral.ActualFilledNormal
