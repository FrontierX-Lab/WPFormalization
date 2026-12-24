import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.FullWordCut.AxisSets
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCutTraceCongruence

/-! The chosen native axis of an original deck primitive is exactly an
original deck translate of its original PSL axis, with physical sign free. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WordMinimum WP.V5.Local.BasedCarrier WP.V5.Local.FullWordCut
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- Change the chosen lift to the original native representative of its
same original class while retaining the full physical axis. -/
theorem original_native_reference_axis_is_original_lift
    {m : ℕ} (A : Fin m → PSLAxis Γ) (i : Fin m) :
    let b := nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l A i)
    ∃ d : Deck Γ, (fun z : ℍ => (d : PSL2) • z) '' range (A i).axis = range b.axis := by
  let a := nativePrimitiveAxis Γ l (A i)
  let c := Classes.representative l.group (Classes.classOf l.group a)
  let b := nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l A i)
  let E := (deckEquiv l.group).symm.trans l.equivalence
  have hA : E a.deck = (A i).deck := by
    change l.equivalence ((deckEquiv l.group).symm
      (deckEquiv l.group (l.equivalence.symm (A i).deck))) = _
    rw [MulEquiv.symm_apply_apply,MulEquiv.apply_symm_apply]
  have hB : E c.deck = b.deck := rfl
  have hc : Classes.classOf l.group a = Classes.classOf l.group c :=
    (Classes.class_representative l.group _).symm
  have h : pslConjugateOrInverse (A i).deck b.deck := by
    rcases (Classes.class_eq_iff l.group a c).mp hc with ⟨z,hz | hz⟩
    · refine ⟨E z,Or.inl ?_⟩
      rw [←hA,←hB,hz,map_mul,map_mul,map_inv]
    · refine ⟨E z,Or.inr ?_⟩
      rw [←hA,←hB,hz,map_mul,map_mul,map_inv,map_inv]
  obtain ⟨d,hd⟩ := conjugateOrInverse_axisSet Γ (A i) b h
  rw [axisSet_eq_range _ _ b.isometry _ b.period_pos b.translates,
    axisSet_eq_range _ _ (A i).isometry _ (A i).period_pos (A i).translates] at hd
  exact ⟨d,hd.symm⟩

#print axioms original_native_reference_axis_is_original_lift

end WP.V5.Local.CutTree
