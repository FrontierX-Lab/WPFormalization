import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.Observable

/-! ONE exact full-pattern joint-Borel candidate for independent Root review.
No proof-only leaf, sorry, axiom or inhabitant is introduced. The subsequent
application theorem is explicitly CONDITIONAL on this unproved candidate. -/
noncomputable section
set_option autoImplicit false
universe u v w
open Set MeasureTheory
namespace WP.V5.AllFaceOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.OrbitalPartition

/-- Normal arbitrary fixed zero-pattern and finite sorting, literal source
representations/group equality, and the OWN quotient AH on the existing total
moduli Borel space. The point selection has NO measurability field. This is
only a proposed ordinary statement, not its proof or an approved input. -/
def ClassicalAllFaceJointBorelTarget
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M) : Prop :=
  ∀(h a k:ℕ)(st:WP.Stable h (a+k)),1≤k →
    ∀(Z:Set (Fin (a+k))) (sigma:Equiv.Perm (Fin (a+k)))
      (hSort:∀i,sigma i∈Z↔i.val<a)
      (d:FaceSourceSelection W0 h a k st Z sigma),
    ∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →
      Measurable (faceOrbital W0 h a k st Z sigma hSort d Slices M N f T)

/-- Actual application of the PROPOSED regularity input. The existing normal
geometric input constructs d before ALL tests; no selector is assumed Borel.
This conditional lemma does NOT prove or inhabit the joint-Borel target. -/
theorem source_application_of_joint_borel
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    (hJoint:ClassicalAllFaceJointBorelTarget W0 Slices M N)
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
            huangFillingOrbital (p.surface Slices M) f T := by
  obtain ⟨d⟩:=exists_face_source_selection W0 Slices h a k st Z sigma hSort
  refine ⟨d,?_⟩
  intro f T B hf
  exact ⟨hJoint h a k st hk Z sigma hSort d f T B hf,
    fun t p C hp=>faceOrbital_group_value W0 h a k st Z sigma hSort d Slices M N t p C hp f T⟩

end WP.V5.AllFaceOrbital
