import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Catalog
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Physical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- All actual ordered leading pairs, ALL finite cap allocations and their
actual star orbits. Physical cutoff is arbitrary, not a collar cutoff. -/
theorem weightedSum_eq_stars (hg : 1≤g) (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ≥0∞) :
    weightedSum H T X L F=
      ∑k : CapType n,generalPlanarStarWindowSum T g n 2 (capCounts k) (pairLengthTest L F) X := by
  let S : Set (StarIndex H T X) := {j | ∀i,H.length (j.2.2.val i)≤L}
  symm
  calc
    _ = ∑'j : StarIndex H T X,if ∀i,H.length (j.2.2.val i)≤L then F (fun i => H.length (j.2.2.val i)) else 0 := by
      symm
      rw [ENNReal.tsum_sigma',tsum_fintype]
      apply Finset.sum_congr rfl
      intro k _
      rw [ENNReal.tsum_sigma']
      rfl
    _ = ∑'j : StarIndex H T X,S.indicator (fun j => F (fun i => H.length (j.2.2.val i))) j := by
      apply tsum_congr
      intro j
      by_cases hj : ∀i,H.length (j.2.2.val i)≤L
      · rw [ite_eq_left hj,Set.indicator_of_mem (show j∈S from hj)]
      · rw [ite_eq_right hj,Set.indicator_of_notMem (show j∉S from hj)]
    _ = ∑'j : S,F (fun i => H.length (j.val.2.2.val i)) :=
      (tsum_subtype S (fun j => F (fun i => H.length (j.2.2.val i)))).symm
    _ = ∑'j : ShortIndex H T X L,F (lengths H (shortToPair H T X L j).val) := by
      apply tsum_congr
      intro j
      unfold lengths
      rw [shortToPair_tuple]
    _ = ∑'p : {p : Pair H X L // Leading H T p},F (lengths H p.val) :=
      (shortIndexEquiv H T hg X L).tsum_eq (fun p => F (lengths H p.val))
    _ = _ := by
      rw [tsum_fintype]
      exact (selectedSum_eq_subtype H X L (Leading H T) F).symm

/-- Finite cap types are exactly the original double box with unstable
terms zero; no total-size overflow is removed here. -/
lemma capType_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ→ℕ→M) :
    (∑k : CapType n,f k.val.1.val k.val.2.val)=
      ∑k∈Finset.range (n+1),∑l∈Finset.range (n+1),if 2≤k ∧ 2≤l then f k l else 0 := by
  have he : (∑k : CapType n,f k.val.1.val k.val.2.val)=
      ∑kl : Fin (n+1)×Fin (n+1),if 2≤kl.1.val ∧ 2≤kl.2.val then f kl.1.val kl.2.val else 0 := by
    simpa only [Finset.sum_filter] using
      (Finset.sum_subtype (Finset.univ.filter (fun kl : Fin (n+1)×Fin (n+1) => 2≤kl.1.val ∧ 2≤kl.2.val))
        (by simp) (fun kl => f kl.1.val kl.2.val)).symm
  rw [he,Fintype.sum_prod_type]
  change (∑k : Fin (n+1),∑l : Fin (n+1),if 2≤k.val ∧ 2≤l.val then f k.val l.val else 0)=_
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑l : Fin (n+1),if 2≤k ∧ 2≤l.val then f k l.val else 0) (n+1)]
  apply Finset.sum_congr rfl
  intro k _
  exact Fin.sum_univ_eq_sum_range (fun l => if 2≤k ∧ 2≤l then f k l else 0) (n+1)

lemma physical_star_integrand (P : PsiTheory) (g n : ℕ) (k : CapType n) (R : Fin 2→ℝ) :
    generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R=
      rootEnd P g (n-(k.val.1.val+k.val.2.val)) R*
        WP.V5.Stage1.PositivePlanar.oneBoundaryEnd P 0 k.val.1.val (R 0)*
        WP.V5.Stage1.PositivePlanar.oneBoundaryEnd P 0 k.val.2.val (R 1) := by
  dsimp only [generalPlanarStarVolumeIntegrand,generalPlanarStarRootLengths,generalPlanarStarLeafLengths,
    rootEnd,WP.V5.Stage1.PositivePlanar.oneBoundaryEnd]
  rw [show (∑i,capCounts k i)=k.val.1.val+k.val.2.val from Fin.sum_univ_two _]
  simp only [Fin.prod_univ_two,capCounts,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

lemma physical_star_prefactor (P : PsiTheory) (g n : ℕ) (k : CapType n) (R : Fin 2→ℝ) :
    ((n.descFactorial (∑i,capCounts k i) : ℝ)/
      (volumeModel P g n*∏i,((capCounts k i).factorial : ℝ)))*
        generalPlanarStarVolumeIntegrand P g n 2 (capCounts k) R=
      physicalTerm P g n k.val.1.val k.val.2.val R := by
  rw [physical_star_integrand]
  simp only [Fin.sum_univ_two,Fin.prod_univ_two,capCounts,Matrix.cons_val_zero,
    Matrix.cons_val_one,physicalTerm]
  ring

variable (MI : MirzakhaniIntegration G H T)
include MI in
lemma weightedSum_measurable (hg : 1≤g) (L : ℝ) (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) := by
  simp_rw [weightedSum_eq_stars H T hg]
  apply Finset.measurable_sum
  intro k _
  exact Measurable.tsum fun o => MI.orbitSum_measurable o.val _ (pairLengthTest_measurable L F hF)

end WP.V5.Stage1.TwoPlanarCaps
