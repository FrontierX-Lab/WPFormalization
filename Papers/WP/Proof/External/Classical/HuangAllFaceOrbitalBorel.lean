import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Target
import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.ActualBorel

/-! All-face joint Borel regularity of the intrinsic filling-orbital statistic.
The signed primitive-word readout is invariant under the actual marking
transport and descends through the original unmarked Fricke quotient. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AllFaceOrbital.Classical
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- The fixed-face orbital statistic is jointly Borel on the actual coarse
moduli source, with the original primitive lengths and filling tests. -/
theorem actual_all_face_joint_borel
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) :
    ClassicalAllFaceJointBorelTarget W0 Slices M N := by
  exact actual_all_face_joint_borel_proof W0 Slices M N

end WP.V5.AllFaceOrbital.Classical
