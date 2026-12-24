import Papers.WP.Proof.Local.SourceSlotRealization.Lengths
import Papers.WP.Proof.Local.ActualCutFibres.RootProduct

/-! A normal actual rooted orbit of the reconstructed original source
pattern has its all-edge-star and complete original slot labelling produced.
The allowed individual edge flips are explicitly transported, never removed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
universe u v w z
namespace WP.V5.SourceSlotRealization
open Set WP.External WP.Critical WP.V5.Local WP.V5.ActualCutFibres
open WP.V5.Stage1.RootedClasses
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {k g n : ℕ} (p : SlotPattern k) (h : Fin (Fintype.card (Vertex p))→ℕ)
  (o : RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n))
local notation "c" => rootVertex (skeleton p) {root p} h o (root p)
local notation "I" => selectedIsomorphism T (skeleton p) {root p} h o
local notation "D" => CutSkeleton.cutData (skeleton p) (selectedGenus T (skeleton p) {root p} h o)
  (selectedCusps T (skeleton p) {root p} h o)

/-- Actual selected cuts inherit the SOURCE star, with no star hypothesis,
large-genus restriction or deletion of an exterior-exterior edge premise. -/
theorem selected_actual_star (e : Fin (Fintype.card p.Edge)) :
    ∃b:Fin 2,(T.cut o.val).edgeVertex (e,b)=c := by
  obtain ⟨b,hb⟩:=skeleton_star p e
  let d : Fin 2:=if (I).flip e then b.rev else b
  refine ⟨d,?_⟩
  apply (I).vertexEquiv.injective
  have hr : (I).vertexEquiv c=root p:=(I).vertexEquiv.apply_symm_apply _
  rw [hr,(I).edge_eq]
  have hd : (if (I).flip e then d.rev else d)=b := by
    cases hf:(I).flip e <;> simp only [d,hf,Bool.false_eq_true,ite_false,ite_true,Fin.rev_rev]
  rw [hd]
  exact hb

def selectedSideEquiv : CutSlot.CarrierSide (T.cut o.val) c≃CutSlot.CarrierSide D (root p) :=
  (I).halfEdgeEquiv.subtypeEquiv (by
    intro q
    rw [(I).halfEdgeEquiv_incidence]
    have hr : (I).vertexEquiv c=root p:=(I).vertexEquiv.apply_symm_apply _
    constructor
    · intro he
      exact (congrArg (I).vertexEquiv he).trans hr
    · intro he
      exact (I).vertexEquiv.injective (he.trans hr.symm))

lemma selectedSideEquiv_edge (q : CutSlot.CarrierSide (T.cut o.val) c) :
    (selectedSideEquiv T p h o q).val.1=q.val.1 := rfl

/-- Full original labelled slots on the actual cut component. -/
def actualLab : Fin k≃CutSlot.CarrierSide (T.cut o.val) c :=
  (labData p (selectedGenus T (skeleton p) {root p} h o)
    (selectedCusps T (skeleton p) {root p} h o)).trans (selectedSideEquiv T p h o).symm

lemma actualLab_edge (i : Fin k) :
    (actualLab T p h o i).val.1=
      (labData p (selectedGenus T (skeleton p) {root p} h o)
        (selectedCusps T (skeleton p) {root p} h o) i).val.1 := by
  have he:=selectedSideEquiv_edge T p h o ((actualLab T p h o) i)
  rw [actualLab,Equiv.trans_apply,Equiv.apply_symm_apply] at he
  exact he.symm

lemma actualLab_halfEdge (i : Fin k) :
    (I).halfEdgeEquiv (actualLab T p h o i).val=
      (labData p (selectedGenus T (skeleton p) {root p} h o)
        (selectedCusps T (skeleton p) {root p} h o) i).val := by
  exact congrArg Subtype.val ((selectedSideEquiv T p h o).apply_symm_apply
    (labData p (selectedGenus T (skeleton p) {root p} h o)
      (selectedCusps T (skeleton p) {root p} h o) i))

end WP.V5.SourceSlotRealization
