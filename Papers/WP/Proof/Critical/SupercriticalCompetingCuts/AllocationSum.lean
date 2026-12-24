import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.AllocationWeight

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry

def positiveAllocationWeight (P : PsiTheory) (g n r : ℕ) (u : ℝ)
    (a : Fin (g+1) × (Fin n → Fin 2)) : ℝ :=
  if 1 ≤ a.1.val ∧ 1 ≤ g+1-r-a.1.val ∧ a.1.val+(g+1-r-a.1.val)+r=g+1 ∧
      complexity a.1.val r ≤ complexity (g+1-r-a.1.val) r then
    allocationIntegralTerm P g n a.1.val (g+1-r-a.1.val) r (cutCuspHistogram a.2 0) u else 0

def planarAllocationWeight (P : PsiTheory) (g n r : ℕ) (u : ℝ)
    (a : Fin (g+1) × (Fin n → Fin 2)) : ℝ :=
  if a.1.val=0 ∧ 3 ≤ cutCuspHistogram a.2 0+r then
    allocationIntegralTerm P g n 0 (g-r+1) r (cutCuspHistogram a.2 0) u else 0

lemma positive_allocation_sum (P : PsiTheory) (g n r : ℕ) (u : ℝ) :
    (∑a,positiveAllocationWeight P g n r u a)=positiveRankIntegralBound P g n r u := by
  rw [Fintype.sum_prod_type]
  have he (i : Fin (g+1)) :
      (∑σ:Fin n→Fin 2,positiveAllocationWeight P g n r u (i,σ))=
      if 1 ≤ i.val ∧ 1 ≤ g+1-r-i.val ∧ i.val+(g+1-r-i.val)+r=g+1 ∧
        complexity i.val r ≤ complexity (g+1-r-i.val) r then
        positiveGenusIntegralBound P g n i.val (g+1-r-i.val) r u else 0 := by
    unfold positiveAllocationWeight
    split_ifs with hi
    · dsimp only
      rw [separating_cusp_assignment_sum n
        (fun a => allocationIntegralTerm P g n i.val (g+1-r-i.val) r a u)]
      unfold positiveGenusIntegralBound
      apply Finset.sum_congr rfl
      intro a _ha
      have hc : 2*i.val+a+r-2=complexity i.val r+a := by unfold complexity;omega
      dsimp only [allocationIntegralTerm]
      rw [hc,Nat.cast_add]
      simp only [nsmul_eq_mul]
      ring
    · simp
  simp_rw [he]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    if 1 ≤ i ∧ 1 ≤ g+1-r-i ∧ i+(g+1-r-i)+r=g+1 ∧
      complexity i r ≤ complexity (g+1-r-i) r then
      positiveGenusIntegralBound P g n i (g+1-r-i) r u else 0) (g+1)

lemma planar_allocation_sum (P : PsiTheory) (g n r : ℕ) (u : ℝ) :
    (∑a,planarAllocationWeight P g n r u a)=planarIntegralBound P g n r u := by
  rw [Fintype.sum_prod_type]
  have he (i : Fin (g+1)) :
      (∑σ:Fin n→Fin 2,planarAllocationWeight P g n r u (i,σ))=
      if i.val=0 then planarIntegralBound P g n r u else 0 := by
    by_cases hi : i.val=0
    · simp only [planarAllocationWeight,hi,true_and]
      rw [separating_cusp_assignment_sum n (fun a => if 3 ≤ a+r then
        allocationIntegralTerm P g n 0 (g-r+1) r a u else 0)]
      simp only [ite_true]
      unfold planarIntegralBound
      apply Finset.sum_congr rfl
      intro a _ha
      by_cases ha : 3 ≤ a+r
      · simp only [ha,ite_true,nsmul_eq_mul,allocationIntegralTerm]
        ring
      · simp [ha]
    · simp [planarAllocationWeight,hi]
  simp_rw [he]
  have hval (i:Fin (g+1)) : i.val=0 ↔ i=0 := by
    constructor
    · intro h;exact Fin.ext h
    · intro h;subst i;rfl
  simp_rw [hval]
  simp

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- Finite source reindexing keeps every original orbit and cusp label.
The numerical premise is discharged by the genuine MI bound at each use. -/
lemma twoSide_event_le_allocation_sum {g n r : ℕ} (hr : 0 < r)
    (A : TwoSideOrbit T g n r → Prop) (u : ℝ)
    (weight : Fin (g+1) × (Fin n → Fin 2) → ℝ)
    (hweight : ∀a,0 ≤ weight a)
    (hOrbit : ∀o,A o → wpProbability G g n {X | ∃f:Fin r→H.Primitive g n X,
      orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f} ≤
      ENNReal.ofReal (weight (twoSideAllocation T hr o))) :
    wpProbability G g n {X | ∃o:TwoSideOrbit T g n r,A o ∧
      ∃f:Fin r→H.Primitive g n X,
        orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f} ≤
      ENNReal.ofReal (∑a,weight a) := by
  let E (o:TwoSideOrbit T g n r) : Set (G.Moduli g n (fun _=>0)) :=
    {X | A o ∧ ∃f:Fin r→H.Primitive g n X,
      orbitLengthPredicate T o.val (2*Real.pi*u*orbitFirstComplexity T hr o) X f}
  have hE (o:TwoSideOrbit T g n r) : wpProbability G g n (E o) ≤
      ENNReal.ofReal (weight (twoSideAllocation T hr o)) := by
    by_cases ho:A o
    · exact (measure_mono (fun _ h=>h.2)).trans (hOrbit o ho)
    · simp [E,ho]
  have hsum : (∑o:TwoSideOrbit T g n r,weight (twoSideAllocation T hr o)) ≤ ∑a,weight a := by
    rw [←Finset.sum_image (twoSideAllocation_injective T hr).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun a _ _=>hweight a)
  calc
    _ = wpProbability G g n (⋃o,E o) := by congr 1;ext X;simp [E]
    _ ≤ ∑o,wpProbability G g n (E o) := by
      simpa only [tsum_fintype] using measure_iUnion_le E
    _ ≤ ∑o,ENNReal.ofReal (weight (twoSideAllocation T hr o)) := Finset.sum_le_sum (fun o _=>hE o)
    _ = ENNReal.ofReal (∑o:TwoSideOrbit T g n r,weight (twoSideAllocation T hr o)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun o _=>hweight _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal hsum

end WP.V5.CompetingCuts
