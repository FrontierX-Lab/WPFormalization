import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Critical.TrueCutRecording.CutIntegrationTarget
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The actual original WP peripheral labels supply the native SL cusp
labels with their required SourceLabelsAgree conjugacy/inversion property.
Only the original complete peripheral system is used; no arbitrary cusp
permutation or target-law premise is inserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
universe u v w
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.SourceCuspLabels
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.CoreEndsDictionary WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

section LabelsAtLift

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) {g n : ℕ}
  (L : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))

/-- The original cusp-label agreement on an explicitly supplied coherent
lift, with the same conjugacy and inversion in the actual ambient deck. -/
def SourceLabelsAgreeAtLift
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
    (hg : WP.Stable g n) : Prop :=
  ∀ X j, ∃ q : sourceDeck (A.model g n X).surface,
    let a : PSL2 := ((L X).equivalence (cuspClassPrimitive (L X).group (β X j)).val).val
    let b : PSL2 := ((W0.typeData g n hg).sourceCusps X).peripheral.generator j
    a = q.val * b * q.val⁻¹ ∨ a = q.val * b⁻¹ * q.val⁻¹

/-- The same complete peripheral system supplies cusp labels on the
given coherent lift. -/
theorem exists_actual_source_cusp_labels_at_lift (hg : WP.Stable g n) :
    ∃ β, SourceLabelsAgreeAtLift A hcA W0 L β hg := by
  let beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group := fun X => by
    let l := L X
    let : DiscreteTopology l.group := source_lift_discrete (A.model g n X).surface l
    let : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l
    exact peripheralCuspEquiv (SB.group g n hg X) l
      ((W0.typeData g n hg).sourceCusps X).peripheral
  refine ⟨beta, ?_⟩
  intro X j
  let l := L X
  let : DiscreteTopology l.group := source_lift_discrete (A.model g n X).surface l
  let : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l
  let Gamma := SB.group g n hg X
  let Q := ((W0.typeData g n hg).sourceCusps X).peripheral
  have hcls : (Quotient.mk (parabolicCuspSetoid l.group)
      (peripheralPrimitive Gamma l Q j) : ParabolicCuspClass l.group) =
      Quotient.mk (parabolicCuspSetoid l.group) (cuspClassPrimitive l.group (beta X j)) := by
    change beta X j = Quotient.mk (parabolicCuspSetoid l.group)
      (cuspClassPrimitive l.group (beta X j))
    exact (Quotient.out_eq (beta X j)).symm
  have hbase : l.equivalence (peripheralPrimitive Gamma l Q j).val = Q.generator j :=
    l.equivalence.apply_symm_apply (Q.generator j)
  obtain ⟨b, hb | hb⟩ := (parabolicCuspClass_eq_iff l.group
    (peripheralPrimitive Gamma l Q j) (cuspClassPrimitive l.group (beta X j))).mp hcls
  · refine ⟨l.equivalence b, Or.inl ?_⟩
    have he := congrArg l.equivalence hb
    have hh := congrArg (fun z : Deck Gamma => (z : PSL2)) he
    simpa only [map_mul,map_inv,hbase,Subgroup.coe_mul,Subgroup.coe_inv] using hh
  · refine ⟨l.equivalence b, Or.inr ?_⟩
    have he := congrArg l.equivalence hb
    have hh := congrArg (fun z : Deck Gamma => (z : PSL2)) he
    simpa only [map_mul,map_inv,hbase,Subgroup.coe_mul,Subgroup.coe_inv] using hh

end LabelsAtLift

/-- The original canonical lift is one instance of the same peripheral
construction. -/
theorem exists_actual_source_cusp_labels
    {P:WP.PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
    (g n:ℕ) (hg:WP.Stable g n) :
    ∃beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
      (chosenSourceLift (A.model g n X).surface).group,
      SourceLabelsAgree A hcA beta W0 hg :=
  exists_actual_source_cusp_labels_at_lift A hcA W0
    (fun X => chosenSourceLift (A.model g n X).surface) hg

end WP.V5.SourceCuspLabels
