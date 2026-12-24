import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.SourceBranches

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical

lemma finite_event_union {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (E : ι→Set α) : μ {X | ∃i,X∈E i} ≤ ∑i,μ (E i) := by
  have he : {X | ∃i,X∈E i}=⋃i,E i := by ext X;simp
  rw [he]
  simpa only [tsum_fintype] using measure_iUnion_le E

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

def allPositiveSourceEvent (g n : ℕ) (u : ℝ) : Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃t:Fin (g+1),X∈positiveTwoSideRankEvent T g n (t.val+1) (by omega) u}

def allSmallPlanarSourceEvent (g n : ℕ) (u : ℝ) : Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃r:Fin (g+1),∃hr:2≤r.val,2*r.val≤g ∧
    X∈planarTwoSideRankEvent T g n r.val (by omega) u}

theorem all_positive_source_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (allPositiveSourceEvent T g n u) ≤
      ENNReal.ofReal (allPositiveIntegralBound P g n (g+1) u) := by
  have hnn (r:ℕ) : 0 ≤ positiveRankIntegralBound P g n (r+1) u := by
    rw [←positive_allocation_sum]
    apply Finset.sum_nonneg
    intro a _ha
    unfold positiveAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ _ _ hn (by omega) u
    · exact le_rfl
  calc
    _ ≤ ∑t:Fin (g+1),wpProbability G g n
        (positiveTwoSideRankEvent T g n (t.val+1) (by omega) u) := finite_event_union _ _
    _ ≤ ∑t:Fin (g+1),ENNReal.ofReal (positiveRankIntegralBound P g n (t.val+1) u) :=
      Finset.sum_le_sum (fun t _=>positive_source_rank_bound T MI RG hg hn (by omega) u hu)
    _ = ENNReal.ofReal (∑t:Fin (g+1),positiveRankIntegralBound P g n (t.val+1) u) :=
      (ENNReal.ofReal_sum_of_nonneg (fun t _=>hnn t.val)).symm
    _ = _ := by
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun t=>positiveRankIntegralBound P g n (t+1) u) (g+1)

theorem all_small_planar_source_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (allSmallPlanarSourceEvent T g n u) ≤
      ENNReal.ofReal (allSmallPlanarIntegralBound P g n u) := by
  let E (r:Fin (g+1)) : Set (G.Moduli g n (fun _=>0)) :=
    {X | ∃hr:2≤r.val,2*r.val≤g ∧ X∈planarTwoSideRankEvent T g n r.val (by omega) u}
  let W (r:ℕ) : ℝ := if 2≤r ∧ 2*r≤g then planarIntegralBound P g n r u else 0
  have hW (r:ℕ) : 0 ≤ W r := by
    dsimp only [W]
    split_ifs with h
    · rw [←planar_allocation_sum]
      apply Finset.sum_nonneg
      intro a _ha
      unfold planarAllocationWeight
      split_ifs
      · exact allocationIntegralTerm_nonneg P g n _ _ _ _ hn (by omega) u
      · exact le_rfl
    · exact le_rfl
  have hE (r:Fin (g+1)) : wpProbability G g n (E r) ≤ ENNReal.ofReal (W r.val) := by
    by_cases hr:2≤r.val ∧ 2*r.val≤g
    · have he : E r=planarTwoSideRankEvent T g n r.val (by omega) u := by
        ext X;simp [E,hr.1,hr.2]
      rw [he]
      simpa only [W,hr,true_and,ite_true] using planar_source_rank_bound T MI RG hg hn hr.1 hr.2 u hu
    · have he : E r=∅ := by ext X;simp only [E,mem_ofPred_eq,mem_empty_iff_false];tauto
      simp [he,W,hr]
  calc
    _ ≤ ∑r:Fin (g+1),wpProbability G g n (E r) := finite_event_union _ E
    _ ≤ ∑r:Fin (g+1),ENNReal.ofReal (W r.val) := Finset.sum_le_sum (fun r _=>hE r)
    _ = ENNReal.ofReal (∑r:Fin (g+1),W r.val) :=
      (ENNReal.ofReal_sum_of_nonneg (fun r _=>hW r.val)).symm
    _ = _ := by congr 1;exact Fin.sum_univ_eq_sum_range W (g+1)

end WP.V5.CompetingCuts
