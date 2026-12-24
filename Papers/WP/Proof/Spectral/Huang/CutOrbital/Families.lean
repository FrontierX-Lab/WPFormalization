import Papers.WP.Proof.Spectral.Huang.AllFaceOrbital.AnyDimension
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! Actual intrinsic AH families on the ORIGINAL component references and
zero-slot patterns. Positive-boundary components have genuine source values;
components with no positive slot are explicitly excluded by zero. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped Classical
namespace WP.V5.CutOrbital
open WP.External WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.OrbitalPartition
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.GenuineChildCut

/-- One actual component family precedes ALL tests. The every-group value
and measurability are outputs, not assumed fields of a source interface.
No claim is made about the all-cusp/no-positive-boundary AH statistic. -/
theorem exists_cut_component_orbitals
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} {A:AmbientRealization H}
    {hc:CompleteAmbient A} {B0:SourceBundle A hc} (W0:ClassicalWPSource B0)
    (Slices:ClassicalBorderedSlices W0) (M:HuangBorderedModuliFamily.{u,v,w} G)
    (N:NativeBorderedFamilySource Slices M)
    {n r:ℕ} (D:MulticurveCutData n r)
    (st:∀c,WP.Stable (D.genus c) (D.boundaryCount c)) :
    ∃F:∀c:Fin D.components,(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ,
      ∀c,
        (¬(∃i,i∉zeroSlots D c) →∀f T q,F c f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (F c f T)) ∧
        ((∃i,i∉zeroSlots D c) →
          (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            F c f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T) := by
  have hEach (c:Fin D.components):
      ∃Fc:(ℝ→ℝ)→ℝ→PieceTotal W0 D st c→ℝ,
        (¬(∃i,i∉zeroSlots D c) →∀f T q,Fc f T q=0) ∧
        (∀(f:ℝ→ℝ)(T B:ℝ),HuangTest f T B →Measurable (Fc f T)) ∧
        ((∃i,i∉zeroSlots D c) →
          (∀t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c),
            ∃(p:MarkedCarrierPoint W0)(C:PSL2),
              t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
                (markedImage p.representation).val.group) ∧
          ∀(f:ℝ→ℝ)(T:ℝ)
            (t:TotalRepresentation (pieceReference W0 D st c) (zeroSlots D c))
            (p:MarkedCarrierPoint W0)(C:PSL2),
            t.val.2.hom.range.map (MulAut.conj C).toMonoidHom=
              (markedImage p.representation).val.group →
            Fc f T (Quot.mk _ t)=huangFillingOrbital (p.surface Slices M) f T) := by
    by_cases hp:∃i,i∉zeroSlots D c
    · obtain ⟨F,hPoint,hMeas,hValue⟩:=AllFaceOrbital.exists_actual_joint_orbital_family
        W0 Slices M N (D.genus c) (D.boundaryCount c) (st c) (zeroSlots D c) hp
      exact ⟨F,fun hn=>(hn hp).elim,hMeas,fun _=>⟨hPoint,hValue⟩⟩
    · exact ⟨fun _ _ _=>0,fun _ _ _ _=>rfl,fun _ _ _ _=>measurable_const,
        fun hpos=>(hp hpos).elim⟩
  choose F hF using hEach
  exact ⟨F,hF⟩

end WP.V5.CutOrbital
