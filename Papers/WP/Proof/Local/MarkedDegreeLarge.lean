import Papers.WP.Proof.Local.MarkedDegreeWeight

/-! Sum the arity tail over the generations reached by a finite word. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem generationCost_mem {s : MarkedSpatialShape} {m : ℕ × ℕ} (hm : m ∈ s.code) :
    ∃ d < s.code.length, degreeCost m ≤ generationCost d s := by
  induction s with
  | node k q ih =>
    rw [code,ordinaryJoinMarkedWord,List.length_cons]
    rw [code,ordinaryJoinMarkedWord] at hm
    rcases List.mem_cons.mp hm with rfl|h
    · exact ⟨0,by omega,by rw [generationCost]⟩
    obtain ⟨x,hx,hm⟩ := List.mem_flatten.mp h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨d,hd,he⟩ := ih i hm
    refine ⟨d+1,Nat.succ_lt_succ (hd.trans_le (List.sublist_flatten_of_mem hx).length_le),?_⟩
    rw [generationCost]
    exact he.trans (Finset.single_le_sum (f := fun j => generationCost d (q j))
      (fun _ _ => bot_le) (Finset.mem_univ i))

def costExceeded (D : ℕ) (a : ℝ≥0∞) : Set Word :=
  {w | w.length ≤ D ∧ ∃ m ∈ w, a ≤ degreeCost m}

theorem degreeCost_tail (D : ℕ) (a : ℝ≥0∞) :
    a * originalOrdinaryMarkedWordLaw (costExceeded D a) ≤ D * costMean := by
  let μ := originalOrdinaryMarkedWordLaw
  let U (d : ℕ) := {w | a ≤ liftWeight (generationCost d) w}
  have hu (d : ℕ) : a * μ (U d) ≤ costMean := by
    rw [← generationCost_mean d]
    exact mul_meas_ge_le_lintegral₀
      (measurable_of_countable (liftWeight (generationCost d))).aemeasurable a
  have he : costExceeded D a ≤ᵐ[μ] ⋃ d ∈ Finset.range D, U d := by
    filter_upwards [originalOrdinaryMarkedWordLaw_ae_reads] with w hw
    obtain ⟨s,rfl⟩ := decode w hw
    rintro ⟨hs,m,hm,ha⟩
    obtain ⟨d,hd,hg⟩ := generationCost_mem hm
    refine mem_iUnion₂.mpr ⟨d,Finset.mem_range.mpr (hd.trans_le hs),?_⟩
    change a ≤ liftWeight (generationCost d) s.code
    rw [liftWeight_code]
    exact ha.trans hg
  refine le_trans (mul_le_mul' le_rfl ((measure_mono_ae he).trans
    (measure_biUnion_finset_le _ _))) ?_
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun i _ => hu i)).trans (by simp)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
