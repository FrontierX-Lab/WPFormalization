import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.Definitions

/-! The actual lifted compact boundary is parameterized by the original
finite boundary cycles used to construct the augmented cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

universe u w
open Set Topology

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.V5.Stage1.SubsurfaceCandidate

variable {X : Type u} [MetricSpace X] {Y : Type} [TopologicalSpace Y] [T2Space Y]
  (N : EmbeddedNetwork.{u,w} X) (D : NeighborhoodData N)
  (C : WP.External.FiniteCyclicIntervalGeometry.Classics)

local notation "Cycle" => D.rotation.BoundaryCycle N
local notation "n" => Fintype.card Cycle
local notation "I" => (Fintype.equivFin Cycle).symm

/-- Each boundary component of the lifted compact region is the literal
lift of one whole original once-traversed boundary cycle. The original
cyclic parameter is preserved. -/
theorem lifted_neighborhood_frontier_cycles (V : Set Y) (e : D.region ≃ₜ V)
    (hV : IsClosed V) (hFront : ∀ x : D.region, x.val ∈ frontier D.region ↔ (e x).val ∈ frontier V) :
    ∃ eV : (Fin n × LoopCircle) ≃ₜ frontier V,
      ∀ (i : Fin n) (t : unitInterval), (boundaryCircleLoop eV i).map t =
        (e (D.boundaryHomeo ((cycleClosedLoop N D.rotation C (I i)).map t)).val).val := by
  let g (i : Fin n) (s : LoopCircle) := D.boundaryHomeo (cycleCircleMap N D.rotation C (I i) s)
  let f : Fin n × LoopCircle → frontier V := fun p =>
    ⟨(e (g p.1 p.2).val).val,(hFront _).mp (g p.1 p.2).property⟩
  have hCont : Continuous f := continuous_prod_of_discrete_left.mpr fun i =>
    ((continuous_subtype_val.comp (e.continuous.comp
       (continuous_subtype_val.comp (D.boundaryHomeo.continuous.comp
         (cycleCircleMap N D.rotation C (I i)).continuous)))).subtype_mk _)
  have hInj : Function.Injective f := by
    rintro ⟨i,s⟩ ⟨j,t⟩ h
    have he : (e (g i s).val).val = (e (g j t).val).val :=
      congrArg (fun p : frontier V => p.val) h
    have hg : g i s = g j t := Subtype.ext (e.injective (Subtype.ext he))
    have hEq : cycleCircleMap N D.rotation C (I i) s = cycleCircleMap N D.rotation C (I j) t :=
      D.boundaryHomeo.injective hg
    have hij : i = j := (I).injective
      ((boundaryWalkCycle_cycleCircleMap N D.rotation C (I i) s).symm.trans
        ((congrArg (boundaryWalkCycle N D.rotation) hEq).trans
          (boundaryWalkCycle_cycleCircleMap N D.rotation C (I j) t)))
    subst j
    exact Prod.ext rfl (cycleCircleMap_injective N D.rotation C (I i) hEq)
  have hSurj : Function.Surjective f := by
    intro y
    let q : V := ⟨y.val,hV.frontier_subset y.property⟩
    let x := e.symm q
    have hx : x.val ∈ frontier D.region := (hFront x).mpr (by
      change (e (e.symm q)).val ∈ frontier V
      rw [e.apply_symm_apply]
      exact y.property)
    let s := D.boundaryHomeo.symm ⟨x,hx⟩
    let c := boundaryWalkCycle N D.rotation s
    let i := (Fintype.equivFin Cycle) c
    have hi : I i = c := (Fintype.equivFin Cycle).symm_apply_apply c
    have hs : s ∈ range (cycleCircleMap N D.rotation C (I i)) := by
      rw [cycleCircleMap_range,hi]
      rfl
    obtain ⟨a,ha⟩ := hs
    refine ⟨(i,a),Subtype.ext ?_⟩
    change (e (g i a).val).val = y.val
    change (e (D.boundaryHomeo (cycleCircleMap N D.rotation C (I i) a)).val).val = y.val
    rw [ha,D.boundaryHomeo.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply q)
  let eV := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hInj,hSurj⟩) hCont
  exact ⟨eV,fun _ _ => rfl⟩

end WP.V5.Stage1.LeafNeighborhood
