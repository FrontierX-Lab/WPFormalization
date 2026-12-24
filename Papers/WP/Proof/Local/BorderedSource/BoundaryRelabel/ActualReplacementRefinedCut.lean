import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingleCuffReplacementAxis
import Papers.WP.Proof.Geometry.HyperbolicSimpleRepresentativeInvariant

/-! Insert the actual primitive replacement into the exact retained
multicurve, keeping the original order of all other cuffs. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (ι : Fin k ↪ Fin r)

include hi hs hd in
theorem actual_ordered_primitive_replacement_refined_cut
    (e : Fin r) (hOmit : ∀ i : Fin r, i ∉ range ι ↔ i = e)
    (a : PrimitiveAxis (DeckGroup Δ) univ) (ha : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ complement Δ (orderedCut Δ (κ ∘ ι))) :
    ∃ κ' : Fin r → Classes.Primitive Δ,
      κ' e = Classes.classOf Δ a ∧ κ' ∘ ι = κ ∘ ι ∧ Injective κ' ∧
      (∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
        (Ico 0 (Classes.length Δ (κ' i)))) ∧
      ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)) := by
  classical
  let c := Classes.classOf Δ a
  let κ' := fun i : Fin r => if i = e then c else κ i
  have hTrace : Classes.trace Δ c = (primitiveLoop Δ a).trace := by
    rw [Classes.trace_classOf]
    ext p
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact primitive_axis_mem_trace Δ a t
    · rintro ⟨t,rfl⟩
      exact ⟨a.axis ((t : ℝ)*a.period),mem_range_self _,rfl⟩
  have hKeep (i : Fin r) (h : i ≠ e) : i ∈ range ι := by
    by_contra hn
    exact h ((hOmit i).mp hn)
  have hAway (i : Fin r) (h : i ≠ e) : Disjoint (Classes.trace Δ c) (Classes.trace Δ (κ i)) := by
    obtain ⟨j,rfl⟩ := hKeep i h
    apply Set.disjoint_left.mpr
    intro p hp hpi
    exact hInside (hTrace ▸ hp) ⟨κ (ι j),Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hpi⟩
  have hNew (i : Fin r) (h : i ≠ e) : c ≠ κ i := by
    intro he
    have hp : OrbitSurface.projection Δ (a.axis 0) ∈ Classes.trace Δ c := by
      rw [Classes.trace_classOf]
      exact ⟨a.axis 0,mem_range_self _,rfl⟩
    exact Set.disjoint_left.mp (hAway i h) hp (he ▸ hp)
  have hSimple : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)) :=
    primitiveClass_simple_representative Δ c (primitiveLoop Δ a) ha
      ((primitiveLoop_unorientedFreelyHomotopic_iff Δ (Classes.representative Δ c) a).mpr
        (Classes.class_representative Δ c))
  refine ⟨κ',ite_eq_left rfl,funext fun j => ?_,?_,?_,?_⟩
  · have hj : ι j ≠ e := by
      intro he
      exact ((hOmit (ι j)).mpr he) (mem_range_self j)
    exact ite_eq_right hj
  · intro i j hij
    by_cases hi' : i = e <;> by_cases hj : j = e
    · exact hi'.trans hj.symm
    · exact (hNew j hj (by simpa only [κ',hi',hj,ite_true,ite_false] using hij)).elim
    · exact (hNew i hi' (by simpa only [κ',hi',hj,ite_true,ite_false] using hij.symm)).elim
    · exact hi (by simpa only [κ',hi',hj,ite_false] using hij)
  · intro i
    by_cases hi' : i = e
    · simpa only [κ',hi',ite_true] using hSimple
    · simpa only [κ',hi',ite_false] using hs i
  · intro i j hij
    by_cases hi' : i = e <;> by_cases hj : j = e
    · exact (hij (hi'.trans hj.symm)).elim
    · simpa only [κ',hi',hj,ite_true,ite_false] using hAway j hj
    · simpa only [κ',hi',hj,ite_true,ite_false] using (hAway i hi').symm
    · simpa only [κ',hi',hj,ite_false] using hd i j hij

#print axioms actual_ordered_primitive_replacement_refined_cut

end WP.V5.BoundaryRelabelProposal
