import Papers.WP.Proof.Geometry.ActualCutCoarsenedSides
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OrderedNativeNestedChamber

/-! Restoring an original seam puts the whole primitive geodesic in its
actual coarse chamber, with precisely the same physical period. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortFillingGeometry
open WP.V5.CutFillingNonsimple
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] {n r k : ℕ}
  (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (I : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "C" => orderedCut Δ (κ ∘ I)
local notation "P" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ I) (hi.comp I.injective)
  (fun i => hs (I i)) (fun i j h => hd (I i) (I j) (I.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β I

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
private theorem ordered_retained_cut_subset : C ⊆ F := by
  classical
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨I i,Finset.mem_univ _,rfl⟩

/-- The whole original omitted cuff lies in the open coarse component
of either original incident side. -/
theorem native_ordered_omitted_seam_trace (i : Fin r) (hiOmit : i ∉ range I) (s : Fin 2) :
    Classes.trace Δ (κ i) ⊆ componentImage Δ C ((η).symm (parent ((P).edgeVertex (i,s)))) := by
  intro p hp
  change p ∈ componentImage Δ C ((η).symm ((η) (nativeCoarsenVertex Δ F C _
    ((componentEquiv Δ κ hi hs hd hf β).symm ((componentEquiv Δ κ hi hs hd hf β)
      (sideVertex Δ κ hi hs hd (i,s)))))))
  simp only [Equiv.symm_apply_apply]
  refine mem_coarse_chamber_of_closure Δ F C (ordered_retained_cut_subset Δ κ I) _
    (frontier_subset_closure (trace_subset_frontier_side_vertex Δ κ hi hs hd (i,s) hp)) ?_
  rintro ⟨d,hdC,hTrace⟩
  classical
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hdC
  exact Set.disjoint_left.mp (hd i (I j) (fun he => hiOmit ⟨j,he.symm⟩)) hp hTrace

/-- The original restored seam has a genuine primitive in its own coarse
surface, with the same ambient marked class and exact physical period. -/
theorem native_ordered_omitted_seam_primitive (i : Fin r) (hiOmit : i ∉ range I) (s : Fin 2) :
    let c := parent ((P).edgeVertex (i,s))
    let Q := pieceAt Δ (κ ∘ I) (hi.comp I.injective) (fun j => hs (I j))
      (fun j l h => hd (I j) (I l) (I.injective.ne h)) hf β c
    ∃ q : Q.model.curves.Primitive,
      Q.primitiveProjection q = κ i ∧ Q.model.curves.length q = Classes.length Δ (κ i) := by
  intro c Q
  have hTrace := native_ordered_omitted_seam_trace Δ κ hi hs hd hf β I i hiOmit s
  have hTrace' : (CompleteFiniteType.completeBorderedGeometry Δ hf).curves.trace (κ i) ⊆
      Q.point '' intrinsicInterior Q.model := by
    dsimp only [Q]
    rw [pieceAt_image]
    intro p hp
    have h : p ∈ componentImage Δ C ((η).symm c) := hTrace hp
    have hC : p ∈ complement Δ C := ambient_image_subset Δ C _ h
    exact ⟨hC,(congrArg (η) ((componentImage_iff Δ C _ ⟨p,hC⟩).mp h)).trans
      ((η).apply_symm_apply c)⟩
  obtain ⟨q,hq⟩ := Q.lift_interior (κ i) hTrace'
  refine ⟨q,hq,?_⟩
  simpa only [hq,CompleteFiniteType.completeBorderedGeometry_length] using (Q.length_preserved q).symm

#print axioms native_ordered_omitted_seam_trace
#print axioms native_ordered_omitted_seam_primitive

end WP.V5.BoundaryRelabelProposal
