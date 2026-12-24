import Papers.WP.Proof.External.Classical.HuangAllFaceOrbitalBorel

/-! The exact approved regularity input is APPLIED to the OWN actual source
construction. No pointwise chooser measurability is assumed or asserted. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

/-- One actual source family precedes ALL tests; its quotient AH is Borel and
has the literal value at EVERY represented original group. The only new input
is the separately approved intrinsic joint-Borel leaf, with no WP/statistic. -/
theorem exists_actual_joint_orbital_source
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (h a k:ℕ) (st:WP.Stable h (a+k)) (hk:1≤k)
    (Z:Set (Fin (a+k))) (sigma:Equiv.Perm (Fin (a+k)))
    (hSort:∀i,sigma i∈Z↔i.val<a) :
    ∃d:FaceSourceSelection W0 h a k st Z sigma,
      ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
        Measurable (faceOrbital W0 h a k st Z sigma hSort d Slices M N f T) ∧
        ∀(t:TotalRepresentation (W0.typeData h (a+k) st).referencePeripheral Z)
          (p:MarkedCarrierPoint W0) (C:PSL2),
          t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
            (markedImage p.representation).val.group →
          faceOrbital W0 h a k st Z sigma hSort d Slices M N f T (Quot.mk _ t)=
            huangFillingOrbital (p.surface Slices M) f T :=
  source_application_of_joint_borel W0 Slices M N
    (Classical.actual_all_face_joint_borel W0 Slices M N) h a k st hk Z sigma hSort

end WP.V5.AllFaceOrbital
