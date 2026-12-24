import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestIncomingChartUnique
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestPatchNoRight
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteAnySideSlotCount

/-! Count the genuine angular charts of an original marked finite code
at its actual strictly admissible, nonright angular value. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteAnySideBaseProposal

open Common VertexRoot CyclicReroot FiniteUniformRootMark FiniteAnySidePriorProposal
open FiniteForestCoding RootPrefixGeometry
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

theorem lift_physical_mark_address (f : FiniteForestSeed) (z : Triangle) (k : ℕ) :
    (finiteMarkedVertex ((cyclicMarkedCode^[k])
      (fullForestMarkedCode (forestVertexGeometryLift (forestVertexGeometry f) z)))).val =
      (finiteMarkedVertex ((cyclicMarkedCode^[k]) (fullForestMarkedCode f))).val := by
  let T := fullForestTree f
  let g := forestVertexGeometryLift (forestVertexGeometry f) z
  let v := (vertexIndexEquiv T).symm (finiteMarkedVertex (fullForestMarkedCode f))
  have hv : (finiteMarkedVertex (fullForestMarkedCode f)).val = vertexAddress T.1 v := by
    rw [← actual_vertexIndex_val,Equiv.apply_symm_apply]
  have hg : (finiteMarkedVertex (fullForestMarkedCode g)).val = vertexAddress T.1 v := hv
  exact (cyclicMarkedCode_iterate_original_address (fullForestMarkedCode g) T rfl v hg k).trans
    (cyclicMarkedCode_iterate_original_address (fullForestMarkedCode f) T rfl v hv k).symm

def actualForestChartPredicate (q : MarkedCode) (a : RootedForestVertexGeometry q.2.2.2.2) : Prop :=
  let f := forestVertexGeometryLift a.1 q.2.2.2.2
  ForestCellSupport f ∧ forestRerootTree f a.2.val = forgetMark q ∧
    (finiteMarkedVertex ((cyclicMarkedCode^[a.2.val]) (fullForestMarkedCode f))).val =
      (finiteMarkedVertex q).val

/-- A contributor to the original marked code's angular chart sum
contains all original child data and the exact chosen physical leaf. -/
def actualForestChartFibre (q : MarkedCode) : Type :=
  {a : RootedForestVertexGeometry q.2.2.2.2 // actualForestChartPredicate q a}

def actualForestChartSlotRank (q : MarkedCode) (a : actualForestChartFibre q) : ℕ :=
  let f := forestVertexGeometryLift a.val.1 q.2.2.2.2
  (leafOrder f.1.shape (forestPhysicalLeafSlot f (forestPhysicalLeafAtRank f a.val.2))).val

def actualForestChartDegree (q : MarkedCode) (a : actualForestChartFibre q) : ℕ :=
  a.val.1.1.shape.numLeaves + 1

private theorem actualForestChartSlotRank_incoming_iff (q : MarkedCode)
    (a : actualForestChartFibre q) :
    actualForestChartSlotRank q a = 0 ↔
      a.val.2.val < (forestUpTree (forestVertexGeometryLift a.val.1 q.2.2.2.2)).1.numLeaves := by
  let f := forestVertexGeometryLift a.val.1 q.2.2.2.2
  let j := forestPhysicalLeafSlot f (forestPhysicalLeafAtRank f a.val.2)
  have hRank : (leafOrder f.1.shape j).val = 0 ↔ j = .inl () := by
    constructor
    · intro h
      apply (leafOrder f.1.shape).injective
      apply Fin.ext
      rw [leafOrder_incoming]
      exact h
    · intro h
      rw [h,leafOrder_incoming]
  exact hRank.trans (forestPhysicalLeafAtRank_slot_incoming_iff f a.val.2)

theorem actualForestChartFibre_exists_unique_incoming (q : MarkedCode)
    (h : StrictAdmissible 0 q.1 q.2.1) (hN : noRightCubicAngles (forgetMark q)) :
    ∃! a : actualForestChartFibre q, actualForestChartSlotRank q a = 0 := by
  obtain ⟨f,k,hk,hT,hM,hP,hC⟩ := exists_incomingChart_covering_marked_vertex q h hN
  let z := q.2.2.2.2
  have hTree : forestRerootTree f k.val = forgetMark q :=
    (forestRerootTree_underlying f k.val).symm.trans hT
  let a : actualForestChartFibre q :=
    ⟨⟨forestVertexGeometry f,k⟩,⟨⟨hP,hC⟩,hTree,(lift_physical_mark_address f z k.val).trans hM⟩⟩
  refine ⟨a,(actualForestChartSlotRank_incoming_iff q a).mpr hk,?_⟩
  intro b hb
  let d := forestVertexGeometryLift b.val.1 z
  let e := forestVertexGeometryLift a.val.1 z
  have hbRank := (actualForestChartSlotRank_incoming_iff q b).mp hb
  have hh := finiteForest_incomingChart_unique d e b.val.2 a.val.2 hbRank hk
    b.property.1 a.property.1 (forgetMark q) h (finiteMarkedVertex q)
    b.property.2.1 a.property.2.1 b.property.2.2.symm a.property.2.2.symm
  have hSigma (a b : RootedForestVertexGeometry z) (hF : a.1 = b.1)
      (hK : a.2.val = b.2.val) : a = b := by
    obtain ⟨a,ka⟩ := a
    obtain ⟨b,kb⟩ := b
    change a = b at hF
    subst b
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hK))
  exact Subtype.ext (hSigma b.val a.val hh.1 hh.2)

end WP.V5.Brownian.BC.FiniteAnySideBaseProposal
