import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlotDisintegration.Predecessor
import Papers.WP.Proof.RandomGeometry.V5BCNative.RedSlots.SectorMass

/-! The actual canonical incoming-red sector generates every angular red
slot, with all native shape and angle coordinates retained. -/
noncomputable section
namespace WP.V5.Brownian.BC.RedSlotDisintegration
open Common VertexRoot CyclicReroot RedSlots MeasureTheory Set

/-- Literal canonical incoming-red angular measure, including the exact
native xi/q weight and the K=1 singleton. No scalar PMF replaces it. -/
def incomingRedAngular (K : ℕ) : Measure RootBlobSeed := rootPatchMeasure.restrict (redSector K 0)

theorem incomingRed_event (K : ℕ) : redSector K 0={d : RootBlobSeed | blackPorts d.1=K ∧ RootPortRed d.1} := by
  ext d
  constructor
  · rintro ⟨hK,hred,hzero⟩
    exact ⟨hK,(redRank_eq_zero_iff d.1 hred).mp hzero⟩
  · rintro ⟨hK,hr⟩
    have hred : redBit d.1=1 := by
      change d.1.redLeaf=some (Sum.inl ()) at hr
      unfold redBit
      rw [hr]
      rfl
    exact ⟨hK,hred,(redRank_eq_zero_iff d.1 hred).mpr hr⟩

/-- This is an equality of FULL restricted measures, not just masses or
angle-free distributions. No global coordinate cycle period is needed. -/
theorem actual_iterate_sector (K : ℕ) : ∀ i : ℕ,i≤K →
    (incomingRedAngular K).map predecessorRootBlob^[i]=rootPatchMeasure.restrict (redSector K i) := by
  intro i
  induction i with
  | zero => intro _;exact Measure.map_id
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ',←Measure.map_map measurable_predecessorRootBlob
      (measurable_predecessorRootBlob.iterate i),ih (by omega)]
    exact actual_predecessor_sector K i (by omega)

/-- ALL red-root slots have their true angular pushforwards. Raw K=0 is
retained without declaring it a probability; K=1 is not discarded. -/
theorem actual_all_red_angular_sum (K : ℕ) :
    rootPatchMeasure.restrict (redDegreeSet K)=
      Measure.sum (fun i : Fin (K+1) => (incomingRedAngular K).map predecessorRootBlob^[i.val]) := by
  ext A hA
  rw [redDegreeSet_eq_iUnion,Measure.restrict_iUnion_apply
    (fun i j hij => redSector_disjoint K i.val j.val (fun h => hij (Fin.ext h)))
    (fun i : Fin (K+1) => measurableSet_redSector K i.val) hA,Measure.sum_apply _ hA]
  apply tsum_congr
  intro i
  rw [actual_iterate_sector K i.val (by omega)]

end WP.V5.Brownian.BC.RedSlotDisintegration
