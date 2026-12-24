import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllocationSum

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

def positiveTwoSideRankEvent (g n r : ℕ) (hr : 0 < r) (u : ℝ) :
    Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃o:TwoSideOrbit T g n r,1 ≤ (twoSideAllocation T hr o).1.val ∧
    ∃f:Fin r→H.Primitive g n X,
      orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f}

def planarTwoSideRankEvent (g n r : ℕ) (hr : 0 < r) (u : ℝ) :
    Set (G.Moduli g n (fun _=>0)) :=
  {X | ∃o:TwoSideOrbit T g n r,(twoSideAllocation T hr o).1.val=0 ∧
    ∃f:Fin r→H.Primitive g n X,
      orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f}

/-- ALL true positive-genus source orbits at fixed arbitrary rank, after
physical orderings and individually labelled cusp allocations. -/
theorem positive_source_rank_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hr : 0 < r) (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (positiveTwoSideRankEvent T g n r hr u) ≤
      ENNReal.ofReal (positiveRankIntegralBound P g n r u) := by
  rw [←positive_allocation_sum]
  apply twoSide_event_le_allocation_sum T hr
    (fun o=>1 ≤ (twoSideAllocation T hr o).1.val) u
  · intro a
    unfold positiveAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ r _ hn hr u
    · exact le_rfl
  · intro o hi
    let R:=orderedOrbitRealization T hr o
    have he:=orderedOrbit_euler T hr o
    have hle:=orderedTwoSide_genus_le (T.cut o.val) hr o.property
    change R.genus 0 ≤ R.genus 1 at hle
    change 1 ≤ R.genus 0 at hi
    change R.genus 0+R.genus 1+r=g+1 at he
    have hj : R.genus 1=g+1-r-R.genus 0 := by omega
    have hc : complexity (R.genus 0) r ≤ complexity (R.genus 1) r := by
      unfold complexity;omega
    have hguard : 1 ≤ (twoSideAllocation T hr o).1.val ∧
        1 ≤ g+1-r-(twoSideAllocation T hr o).1.val ∧
        (twoSideAllocation T hr o).1.val+(g+1-r-(twoSideAllocation T hr o).1.val)+r=g+1 ∧
        complexity (twoSideAllocation T hr o).1.val r ≤
          complexity (g+1-r-(twoSideAllocation T hr o).1.val) r := by
      change 1 ≤ R.genus 0 ∧ 1 ≤ g+1-r-R.genus 0 ∧
        R.genus 0+(g+1-r-R.genus 0)+r=g+1 ∧
        complexity (R.genus 0) r ≤ complexity (g+1-r-R.genus 0) r
      rw [←hj]
      exact ⟨hi,hi.trans hle,he,hc⟩
    simp only [positiveAllocationWeight,hguard]
    exact orbit_occurrence_allocation_bound T MI RG hg hn hr o u hu

/-- Stable planar sides at ALL small ranks retain every cusp allocation;
the empty planar allocations are discarded only by true source stability. -/
theorem planar_source_rank_bound (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    (hg : 3 ≤ g) (hn : 1 ≤ n) (hr : 2 ≤ r) (hrg : 2*r ≤ g)
    (u : ℝ) (hu : 0 ≤ u) :
    wpProbability G g n (planarTwoSideRankEvent T g n r (by omega) u) ≤
      ENNReal.ofReal (planarIntegralBound P g n r u) := by
  have hr0:0<r:=by omega
  rw [←planar_allocation_sum]
  apply twoSide_event_le_allocation_sum T hr0
    (fun o=>(twoSideAllocation T hr0 o).1.val=0) u
  · intro a
    unfold planarAllocationWeight
    split_ifs
    · exact allocationIntegralTerm_nonneg P g n _ _ r _ hn (by omega) u
    · exact le_rfl
  · intro o hi
    have hs:=orbit_allocations_stable T hr0 o
    change Stable (twoSideAllocation T hr0 o).1.val
      (cutCuspHistogram (twoSideAllocation T hr0 o).2 0+r) at hs
    rw [hi] at hs
    have hst : 3 ≤ cutCuspHistogram (twoSideAllocation T hr0 o).2 0+r := by
      unfold Stable at hs;omega
    simp only [planarAllocationWeight,hi,hst,and_self,ite_true]
    have h:=orbit_occurrence_allocation_bound T MI RG hg hn hr0 o u hu
    rw [hi,show g+1-r-0=g-r+1 by omega] at h
    exact h

end WP.V5.CompetingCuts
