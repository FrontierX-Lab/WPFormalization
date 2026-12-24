import Papers.WP.Proof.Local.FullWindowGroups.WindowBorel
import Papers.WP.Proof.Local.UniformPrimitive.CanonicalBridge
import Papers.WP.Proof.Local.Targets.MeasuredQuotients

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane
namespace WP.V5.Local.WindowGroup
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.Statements

theorem actual_windows_of_reconstructed (W : ValidWindows) : actualWindows (surfaceMap W) = W := by
  apply Subtype.ext
  funext n
  have he : (actualFullWindow (surfaceMap W) n).atoms = (W.val n).atoms := by
    apply Finset.ext
    intro a
    rw [mem_actualFullWindow]
    exact carrier_cutoff_iff W.property n a
  exact congrArg Configuration.mk he

/-- Exact full-matrix-window representation with the ORIGINAL counting
sigma-algebras. This is not a primitive-only representation or a law. -/
def fullWindowsMeasurableEquiv : SurfaceGroup ≃ᵐ ValidWindows where
  toFun := actualWindows
  invFun := surfaceMap
  left_inv := reconstruct_actual_windows
  right_inv := actual_windows_of_reconstructed
  measurable_toFun := measurable_actual_windows
  measurable_invFun := measurable_reconstructed_surface

theorem reconstructed_free_action (W : ValidWindows) :
    IsCancelSMul (surfaceMap W).val.group ℍ :=
  WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree _ (surfaceMap W).property.2

/-- The actual complete quotient rooted at I, on the same reconstructed
matrix group. No uniform-area probability on an infinite quotient is used. -/
def reconstructedClass (C : QuotientClassicalGeometry) (W : ValidWindows) : HyperbolicClass C :=
  hyperbolicQuotientClass C (surfaceMap W)

theorem measurable_reconstructed_class (C : QuotientClassicalGeometry) :
    Measurable (reconstructedClass C) :=
  (measurable_hyperbolicQuotientClass C).comp measurable_reconstructed_surface

end WP.V5.Local.WindowGroup
