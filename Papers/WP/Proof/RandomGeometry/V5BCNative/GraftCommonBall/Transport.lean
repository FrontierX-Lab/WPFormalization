import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonBall.NearMin

/-! Exact one-sided metric comparison from the ACTUAL near-minimal chains
and common raw-piece equivalence. Removed-tail barriers are explicit
auxiliary hypotheses, to be supplied by the proved physical barrier. -/
noncomputable section
set_option maxHeartbeats 3000000
open scoped ENNReal
namespace WP.V5.Brownian.BC.GraftCommonBall
open Common VertexRoot FirstCut HeadBlob StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

lemma actual_rawInclusion_injective (d : InfiniteStarSeed) (c : Code) (a : List Bool) :
    Function.Injective (rawInclusion d c a) := by
  intro x y he
  exact Prod.ext (embed_injective d c a (congrArg Prod.fst he)) (congrArg (fun z : GraftRawPoint (starData d c) => z.2) he)

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

/-- No geodesic or minimizing-chain premise. The finite barrier excludes
EVERY visited point of a nearly minimal actual full-quotient chain. -/
theorem actual_common_forward_distance_le
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hbar : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (x y : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h))
    (hx : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x))≤r)
    (hy : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y))≤r) :
    dist (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x))) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) y)))≤
      dist (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x)) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min ε r
  have hη : 0<η := lt_min hε hr
  have hηr : η<2*r := lt_of_le_of_lt (min_le_right ε r) (by linarith)
  obtain ⟨n,p,h0,hn,hcost,hNear,hVisit⟩ := actual_graft_near_min_chain_within_ball
    (starData d (finiteChildCode t)) GF (graftedAreaRoot (starData d (finiteChildCode t)) GF) r hr ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x) ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y) hx hy η hη hηr
  have hnot (j : Fin (n+1)) : ¬ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) (p j).1 :=
    fun hz => (not_lt_of_gt (hbar (p j) hz)) (hVisit j)
  let q (j : Fin (n+1)) : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) :=
    ((actualCommonRegionEquiv d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)).symm ⟨(p j).1,hnot j⟩,(p j).2)
  have hq (j : Fin (n+1)) : (rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q j)=p j :=
    Prod.ext (congrArg Subtype.val ((actualCommonRegionEquiv d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply _)) rfl
  have hq0 : q 0=x := actual_rawInclusion_injective d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) ((hq 0).trans h0)
  have hqn : q ⟨n,by omega⟩=y := actual_rawInclusion_injective d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) ((hq _).trans hn)
  have hCost : (∑ i : Fin n,graftedLinkCost (starData d (finiteChildCode t)) (p i.castSucc) (p i.succ))=
      ∑ i : Fin n,graftedLinkCost (infiniteGraftedData d) ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (q i.castSucc))) ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (q i.succ))) := by
    calc
      _ = ∑ i : Fin n,graftedLinkCost (starData d (finiteChildCode t)) ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q i.castSucc)) ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q i.succ)) :=
        Finset.sum_congr rfl fun i _ => congrArg₂ (graftedLinkCost (starData d (finiteChildCode t))) (hq i.castSucc).symm (hq i.succ).symm
      _ = _ := actual_common_star_chain_cost d t h T ht n q
  have hh := StarInfiniteBarrier.graft_chain_cost_bound (infiniteGraftedData d) GI n (fun j => (rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (q j)))
  rw [hq0,hqn,←hCost] at hh
  have hd := ENNReal.toReal_mono hcost hh
  rw [ENNReal.toReal_ofReal dist_nonneg] at hd
  exact hd.trans (hNear.le.trans (add_le_add le_rfl (min_le_left ε r)))

/-- Reverse comparison keeps the original real terminal and all other
side trees: it uses the inverse SAME actual common-region equivalence. -/
theorem actual_common_inverse_distance_le
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hbar : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z))
    (x y : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h))
    (hx : dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x)))≤r)
    (hy : dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) y)))≤r) :
    dist (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x)) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y))≤
      dist (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x))) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) y))) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let η := min ε r
  have hη : 0<η := lt_min hε hr
  have hηr : η<2*r := lt_of_le_of_lt (min_le_right ε r) (by linarith)
  obtain ⟨n,p,h0,hn,hcost,hNear,hVisit⟩ := actual_graft_near_min_chain_within_ball
    (infiniteGraftedData d) GI (graftedAreaRoot (infiniteGraftedData d) GI) r hr ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x)) ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) y)) hx hy η hη hηr
  have hnot (j : Fin (n+1)) : ¬ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) (p j).1 :=
    fun hz => (not_lt_of_gt (hbar (p j) hz)) (hVisit j)
  let u (j : Fin (n+1)) : CommonRaw d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) :=
    ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)).symm ⟨(p j).1,hnot j⟩,(p j).2)
  let q (j : Fin (n+1)) := (rawEquiv d t h T ht).symm (u j)
  have hu (j : Fin (n+1)) : (rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (u j)=p j :=
    Prod.ext (congrArg Subtype.val ((actualCommonRegionEquiv d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)).apply_symm_apply _)) rfl
  have hu0 : u 0=(rawEquiv d t h T ht) x := actual_rawInclusion_injective d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) ((hu 0).trans h0)
  have hun : u ⟨n,by omega⟩=(rawEquiv d t h T ht) y := actual_rawInclusion_injective d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) ((hu _).trans hn)
  have hq0 : q 0=x := by dsimp only [q];rw [hu0];exact (rawEquiv d t h T ht).symm_apply_apply x
  have hqn : q ⟨n,by omega⟩=y := by dsimp only [q];rw [hun];exact (rawEquiv d t h T ht).symm_apply_apply y
  have he (j : Fin (n+1)) : (rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) (q j))=p j := by dsimp only [q];erw [Equiv.apply_symm_apply];exact hu j
  have hCost : (∑ i : Fin n,graftedLinkCost (starData d (finiteChildCode t)) ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q i.castSucc)) ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q i.succ)))=
      ∑ i : Fin n,graftedLinkCost (infiniteGraftedData d) (p i.castSucc) (p i.succ) := by
    rw [actual_common_star_chain_cost d t h T ht n q]
    exact Finset.sum_congr rfl fun i _ => congrArg₂ (graftedLinkCost (infiniteGraftedData d)) (he i.castSucc) (he i.succ)
  have hh := StarInfiniteBarrier.graft_chain_cost_bound (starData d (finiteChildCode t)) GF n (fun j => (rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) (q j))
  rw [hq0,hqn,hCost] at hh
  have hd := ENNReal.toReal_mono hcost hh
  rw [ENNReal.toReal_ofReal dist_nonneg] at hd
  exact hd.trans (hNear.le.trans (add_le_add le_rfl (min_le_left ε r)))

end Prefix
end WP.V5.Brownian.BC.GraftCommonBall
