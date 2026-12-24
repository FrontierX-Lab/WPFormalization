import Papers.WP.Proof.Local.FunnelMover.Actual
import Papers.WP.Proof.Local.Joint.FrameBase

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped UpperHalfPlane Classical Pointwise
namespace WP.V5.Local.FiberLocalization
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

/-- Actual distance to the SAME invariant upstairs core on the complete
native quotient. The ordinary invariance proof fixes a real geometric set;
there is no carrier decoder, probability law or statistical bound field. -/
def coreRadius (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) : OrbitSurface Gamma → ℝ :=
  Quotient.lift (fun z => infDist z C) (by
    intro x y hxy
    obtain ⟨g,rfl⟩ := MulAction.mem_orbit_iff.mp hxy
    have he : (fun z : UpperHalfPlane => (g : PSL2) • z) '' C=C := hInv g
    calc
      infDist ((g : PSL2) • y) C=
          infDist ((g : PSL2) • y) ((fun z : UpperHalfPlane => (g : PSL2) • z) '' C) :=
        congrArg (infDist ((g : PSL2) • y)) he.symm
      _ = infDist y C := infDist_image (isometry_smul UpperHalfPlane (g : PSL2)))

@[simp] theorem coreRadius_projection (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) (z : UpperHalfPlane) :
    coreRadius Gamma C hInv (projection Gamma z)=infDist z C := rfl

@[fun_prop] theorem continuous_coreRadius (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) : Continuous (coreRadius Gamma C hInv) := by
  have hq : IsOpenQuotientMap (projection Gamma) := MulAction.isOpenQuotientMap_quotientMk
  apply hq.continuous_comp_iff.mp
  change Continuous (fun z : UpperHalfPlane => infDist z C)
  exact continuous_infDist_pt C

def coreNeighborhood (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) (r : ℝ) : Set (OrbitSurface Gamma) :=
  {p | coreRadius Gamma C hInv p≤r}

theorem measurableSet_coreNeighborhood (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) (r : ℝ) :
    MeasurableSet (coreNeighborhood Gamma C hInv r) :=
  (isClosed_le (continuous_coreRadius Gamma C hInv) continuous_const).measurableSet

/-- Exact physical area marginal of the actual core-neighborhood frame
event. No finite-area condition is imposed on the complete quotient. -/
theorem frame_neighborhood_measure (Gamma : SurfaceGroup) (C : Set UpperHalfPlane)
    (hInv : ∀ g : Deck Gamma, (g : PSL2) • C=C) (r : ℝ) :
    frameMeasure Gamma (frameBase Gamma ⁻¹' coreNeighborhood Gamma C hInv r)=
      area Gamma (coreNeighborhood Gamma C hInv r) := by
  rw [←(frameBase_measurePreserving Gamma).map_eq,Measure.map_apply (measurable_frameBase Gamma)
    (measurableSet_coreNeighborhood Gamma C hInv r)]

end WP.V5.Local.FiberLocalization
