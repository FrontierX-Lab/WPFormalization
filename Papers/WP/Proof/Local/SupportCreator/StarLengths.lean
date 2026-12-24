import Papers.WP.Proof.Critical.ActualRecording.SupportStar
import Papers.WP.Proof.Critical.CutBoxIntegral

/-! Exact normal physical-edge dictionary. A carrier perimeter bounds every
cut edge ONLY when every edge meets that component. This hypothesis is genuine
for source carrier patterns, not for an arbitrary connected rooted skeleton. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators
universe u v w z
namespace WP.V5.SupportCreator
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Stage1.ActualRecording WP.Critical

/-- A true formal half-side represents each incident edge. The complete
formal perimeter bounds its physical length, including self-paired sides. -/
theorem star_cut_edge_length_le_perimeter
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
    (κ : Fin r→H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components)
    (hStar : ∀ e : Fin r,∃ b : Fin 2,(T.cut o).edgeVertex (e,b)=c) (e : Fin r) :
    H.length (κ e)≤boundaryLength (R.piece c).boundary := by
  obtain ⟨b,hb⟩:=hStar e
  let i : Fin (R.piece c).model.boundaries:=(R.halfSideEquiv c).symm ⟨(e,b),hb⟩
  have hi : ((R.halfSideEquiv c i).val.1)=e := by
    exact congrArg (fun t : {t : Fin r×Fin 2 // (T.cut o).edgeVertex t=c}=>t.val.1)
      ((R.halfSideEquiv c).apply_symm_apply ⟨(e,b),hb⟩)
  have hl:=actual_slot_physical_length A T o X κ hκ R c i
  rw [hi] at hl
  rw [←hl]
  exact Finset.single_le_sum (fun k _hk=>((R.piece c).model.curves.representative
    ((R.piece c).boundary.curve k)).period_pos.le) (Finset.mem_univ i)

/-- ALL physical lengths of the actual star cut lie in the component's
perimeter box. It does not apply to auxiliary exterior-exterior cut edges. -/
theorem actual_star_cut_lengths_mem_box
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _=>0))
    (κ : Fin r→H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components)
    (hStar : ∀ e : Fin r,∃ b : Fin 2,(T.cut o).edgeVertex (e,b)=c) :
    (fun e=>H.length (κ e))∈cutLengthBox r (boundaryLength (R.piece c).boundary) :=
  ⟨fun e=>(H.length_pos (κ e)).le,fun e=>star_cut_edge_length_le_perimeter A T o X κ hκ R c hStar e⟩

end WP.V5.SupportCreator
