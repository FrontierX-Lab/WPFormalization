import Papers.WP.Proof.Geometry.ActualCylinderH1Trace.CylinderTraceGluing
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.CylinderH1TraceTarget

/-! ONE isolated ordinary leaf, exactly the target approved by Root under
97fc2e0c72274ad4873bb5b3bb7f5ed8419bccb0fa465d909414ec19dae85072.
Its local Sobolev/periodic trace translations remain explicitly deferred.
No spectral threshold, collar estimate, or star comparison is admitted. -/

noncomputable section

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open ClassicalTargets

/-- Standard local cylinder H1 completion and equal-trace weak gluing.
Driver §23, with the exact periodic/complex/local translations recorded in
Root's approval; this is an explicitly deferred classical theorem. -/
theorem cylinder_h1_completion_gluing : CylinderH1CompletionAndGluingTarget := cylinder_h1_completion_gluing_native

end WP.V5.Stage1.FermiCollar.ApprovedClassical
