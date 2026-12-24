import Papers.WP.Proof.Local.FlowSummable
import Papers.WP.Proof.Local.FlowStableZero
import Papers.WP.Proof.Local.FlowReturns
import Papers.WP.Proof.Local.ConformalWitness.NativePoincareBorel

/-! The Hopf–Tsuji–Sullivan criterion for the original frame action.
In the divergent case compact visits follow from a second moment bound.
In the convergent case a typical lifted orbit escapes every compact window. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

theorem native_hopf_tsuji_sullivan (Γ : SurfaceGroup) (z : ℍ) :
    NativeHopfTsujiSullivanAt Γ z := by
  unfold NativeHopfTsujiSullivanAt
  rw [native_poincare_summable_basepoint_iff Γ z UpperHalfPlane.I]
  exact ⟨fun he hs => native_not_ergodic_of_summable Γ hs he,
    fun hd => nativeGeodesicFlowErgodic_of_visits_ne_zero Γ (positive_returns Γ hd)⟩

end WP.V5.Local.ConformalWitness.Hopf
