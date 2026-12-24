import Papers.WP.Proof.Local.SourceSlotRealization.ActualRecovery
import Papers.WP.Proof.Local.SupportCreator.StarLengths

/-! Actual source-pattern positive physical slots, full formal perimeter
and the proved physical box. No star hypothesis remains for these patterns;
the arbitrary connected-skeleton theorem is unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.SourceSlotRealization
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.ActualCutFibres WP.Critical WP.V5.Stage1.ActualRecording
open WP.V5.Stage1.RootedClasses WP.V5.SupportCreator
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H)
  {k g n : ℕ} (p : SlotPattern k) (h : Fin (Fintype.card (Vertex p))→ℕ)
  (o : RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n))
  (X : G.Moduli g n (fun _=>0)) (κ : Fin (Fintype.card p.Edge)→H.Primitive g n X)
  (hκ : T.orbitMem o.val X κ) (R : CutComponentRealization A T o.val X κ hκ)
local notation "c" => rootVertex (skeleton p) {root p} h o (root p)

/-- Complete original source-slot to actual positive boundary-circle map. -/
def physicalSlots : Fin k≃Fin (R.piece c).model.boundaries :=
  (actualLab T p h o).trans (R.halfSideEquiv c).symm

/-- Exact physical periods on all original slots. A self-pair keeps TWO
formal slots, with the same one actual physical edge length. -/
theorem physical_slot_length (i : Fin k) :
    (R.piece c).model.curves.length ((R.piece c).boundary.curve (physicalSlots A T p h o X κ hκ R i))=
      p.slotLengths (fun e=>H.length (κ (edgeLab p e))) i := by
  have he : R.halfSideEquiv c (physicalSlots A T p h o X κ hκ R i)=actualLab T p h o i :=
    (R.halfSideEquiv c).apply_symm_apply _
  have hl:=actual_slot_physical_length A T o.val X κ hκ R c (physicalSlots A T p h o X κ hκ R i)
  rw [he,actualLab_edge] at hl
  have hp:=source_slot_length p (selectedGenus T (skeleton p) {root p} h o)
    (selectedCusps T (skeleton p) {root p} h o) (fun e=>H.length (κ e)) i
  exact hl.trans hp.symm

/-- WHOLE actual formal perimeter equals the original labelled slot sum,
including two sides of every loop and every external root slot. -/
theorem physical_perimeter_eq :
    boundaryLength (R.piece c).boundary=
      ∑i:Fin k,p.slotLengths (fun e=>H.length (κ (edgeLab p e))) i := by
  calc
    _ = ∑i:Fin k,(R.piece c).model.curves.length
        ((R.piece c).boundary.curve (physicalSlots A T p h o X κ hκ R i)) :=
      (Equiv.sum_comp (physicalSlots A T p h o X κ hκ R)
        (fun j=>(R.piece c).model.curves.length ((R.piece c).boundary.curve j))).symm
    _ = _ := Finset.sum_congr rfl (fun i _=>physical_slot_length A T p h o X κ hκ R i)

/-- For true source patterns every actual cut edge lies in the carrier's
perimeter box. The required star is PRODUCED, never a new premise. -/
theorem actual_pattern_lengths_mem_box :
    (fun e=>H.length (κ e))∈cutLengthBox (Fintype.card p.Edge) (boundaryLength (R.piece c).boundary) :=
  actual_star_cut_lengths_mem_box A T o.val X κ hκ R c (selected_actual_star T p h o)

/-- A bound on THIS actual physical root perimeter bounds ALL cut lengths,
without any arbitrary connected-graph claim or extra geometry assumption. -/
theorem actual_pattern_lengths_mem_fixed_box (L : ℝ) (hL : boundaryLength (R.piece c).boundary≤L) :
    (fun e=>H.length (κ e))∈cutLengthBox (Fintype.card p.Edge) L := by
  have hb:=actual_pattern_lengths_mem_box A T p h o X κ hκ R
  exact ⟨hb.1,fun e=>(hb.2 e).trans hL⟩

end WP.V5.SourceSlotRealization
