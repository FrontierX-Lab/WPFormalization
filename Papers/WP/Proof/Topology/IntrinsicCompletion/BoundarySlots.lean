import Papers.WP.Proof.Critical.PantsClusterBoundaryCard
import Papers.WP.Proof.Local.CoreSL.CoreBoundary

/-! Every complete finite disjoint ORIGINAL boundary catalogue indexes all
actual connected components of the intrinsic boundary, retaining formal slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
universe u v
namespace WP.V5.Stage1.IntrinsicCompletion
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical.ShortConfiguration WP.External.ShortLoopStraighteningGeometry
variable (B : BorderedGeometry.{u,v}) (R : BoundaryRealization B)

def slotTrace (i : Fin B.boundaries) : Set (intrinsicBoundary B) :=
  (Subtype.val : intrinsicBoundary B → B.surface.Point) ⁻¹' B.curves.trace (R.curve i)

lemma slotTrace_cover : (⋃ i, slotTrace B R i) = univ := by
  ext p
  simp only [mem_iUnion,mem_univ,iff_true,slotTrace,mem_preimage]
  exact Set.mem_iUnion.mp (R.cover.symm ▸ p.property)

lemma slotTrace_disjoint : Pairwise (fun i j => Disjoint (slotTrace B R i) (slotTrace B R j)) := by
  intro i j hij
  exact (R.disjoint i j hij).preimage _

lemma slotTrace_clopen (i : Fin B.boundaries) : IsClopen (slotTrace B R i) := by
  have hclosed : IsClosed (slotTrace B R i) :=
    (WP.Critical.PantsCluster.primitive_trace_isCompact B (R.curve i)).isClosed.preimage
      continuous_subtype_val
  have hcomp : (slotTrace B R i)ᶜ = ⋃ j : {j : Fin B.boundaries // j ≠ i},
      slotTrace B R j.val := by
    ext p
    constructor
    · intro hp
      have hpB : p.val ∈ ⋃ j, B.curves.trace (R.curve j) := R.cover.symm.subset p.property
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpB
      exact Set.mem_iUnion.mpr ⟨⟨j,fun h => hp (by simpa only [slotTrace,Set.mem_preimage,h] using hj)⟩,hj⟩
    · intro h
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (R.disjoint j.val i j.property) hj
  have hc : IsClosed (slotTrace B R i)ᶜ := by
    rw [hcomp]
    exact isClosed_iUnion_of_finite fun j =>
      (WP.Critical.PantsCluster.primitive_trace_isCompact B (R.curve j.val)).isClosed.preimage
        continuous_subtype_val
  exact ⟨hclosed,by simpa only [compl_compl] using hc.isOpen_compl⟩

lemma slotTrace_connected (i : Fin B.boundaries) : IsConnected (slotTrace B R i) := by
  let f : ℝ → intrinsicBoundary B := fun t => ⟨curveParam B (R.curve i) t,
    R.cover ▸ Set.mem_iUnion.mpr ⟨i,(curveParam_range_eq_trace B _).subset (mem_range_self t)⟩⟩
  have hf : Continuous f := (curveParam_lipschitz B (R.curve i)).continuous.subtype_mk _
  have hr : range f = slotTrace B R i := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact (curveParam_range_eq_trace B _).subset (mem_range_self t)
    · intro hp
      change p.val ∈ B.curves.trace (R.curve i) at hp
      obtain ⟨t,ht⟩ := (curveParam_range_eq_trace B _).symm.subset hp
      exact ⟨t,Subtype.ext ht⟩
  rw [← hr]
  exact ⟨range_nonempty f,isPreconnected_range hf⟩

/-- Complete physical component labels; no ambient projection is quotiented. -/
def componentIndex : ConnectedComponents (intrinsicBoundary B) ≃ Fin B.boundaries :=
  ConnectedComponents.equivOfIsClopenOfIsConnected (slotTrace_clopen B R)
    (slotTrace_disjoint B R) (slotTrace_cover B R) (slotTrace_connected B R)

lemma componentIndex_mk (p : intrinsicBoundary B) (i : Fin B.boundaries)
    (hp : p.val ∈ B.curves.trace (R.curve i)) :
    componentIndex B R (ConnectedComponents.mk p)=i :=
  ConnectedComponents.equivOfIsClopenOfIsConnected_mk (slotTrace_clopen B R)
    (slotTrace_disjoint B R) (slotTrace_cover B R) (slotTrace_connected B R) p hp

lemma componentIndex_mk_iff (p : intrinsicBoundary B) (i : Fin B.boundaries) :
    componentIndex B R (ConnectedComponents.mk p)=i ↔ p.val ∈ B.curves.trace (R.curve i) := by
  constructor
  · intro hi
    have hpB : p.val ∈ ⋃ j, B.curves.trace (R.curve j) := R.cover.symm.subset p.property
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hpB
    have hji := (componentIndex_mk B R p j hj).symm.trans hi
    simpa only [hji] using hj
  · exact componentIndex_mk B R p i

end WP.V5.Stage1.IntrinsicCompletion
