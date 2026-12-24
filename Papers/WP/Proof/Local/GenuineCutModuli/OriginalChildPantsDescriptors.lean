import Papers.WP.Proof.Local.GenuineCutModuli.DescriptorRefinedGluing
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! Refine each original vertex by the literal complete pants diagram
of its fixed original child source. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))

/-- The complete original child chart supplies its own labelled,
geometrically realized pants incidence diagram. -/
def originalChildPantsDescriptor (c : Fin D.components) :
    MulticurveCutData (D.boundaryCount c) (pantsDimension (D.genus c) (D.boundaryCount c)) :=
  let S := W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
  let R := S.reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let C := actualReferencePantsCut R l S.referencePeripheral S.pants
  cutData l.group C.classes C.injective C.simple C.disjoint (actual_reference_native_finite_area R l)
    (peripheralCuspClassEquiv R.val l S.referencePeripheral)

/-- The original child descriptor is connected, consists exactly of
three-ended zero-genus components and has the true child Euler type. -/
theorem original_child_pants_descriptor_properties (c : Fin D.components) :
    let T := originalChildPantsDescriptor W₀ D st c
    T.ConnectedWithin Finset.univ ∧ (∀ v, T.genus v = 0 ∧ T.boundaryCount v = 3) ∧
      pantsDimension (D.genus c) (D.boundaryCount c) + 1 = D.genus c + T.components := by
  let S := W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
  let R := S.reference
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let C := actualReferencePantsCut R l S.referencePeripheral S.pants
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l S.referencePeripheral
  have hT := actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint hf β
    (st c) rfl C.component_count C.component_topology
  refine ⟨cut_connected l.group C.classes C.injective C.simple C.disjoint hf β,fun v => ⟨(hT v).2,(hT v).1⟩,?_⟩
  have hE := cut_euler l.group C.classes C.injective C.simple C.disjoint hf β
  have hg := actual_reference_geometricGenus R l hf S.referencePeripheral S.pants
  change (∑ v, (originalChildPantsDescriptor W₀ D st c).genus v) + _ + 1 = _ at hE
  have hZero (v : Fin (originalChildPantsDescriptor W₀ D st c).components) :
      (originalChildPantsDescriptor W₀ D st c).genus v = 0 := (hT v).2
  simp only [hZero,Finset.sum_const_zero,zero_add] at hE
  exact hE.trans (congrArg (fun j => j + (originalChildPantsDescriptor W₀ D st c).components) hg)

end WP.V5.GenuineChildCut
