import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftCommonBall.Transport

/-! Whole quotient distances, on the two SAME literal common regions.
No intrinsic restriction metric or renormalized area is substituted. -/
noncomputable section
set_option maxHeartbeats 3000000
namespace WP.V5.Brownian.BC.GraftCommonBall
open Common VertexRoot FirstCut StarPrefixCarrier StarPrefixGluing
open WP.V5.Brownian.BC.Geometry

def commonRoot (d : InfiniteStarSeed) (c : Code) (a : List Bool) : CommonRaw d c a :=
  (Sum.inl d.2.1.2.1,d.2.1.2.2.2)

section Prefix
variable (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
  (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T)

theorem actual_common_ball_membership
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z))
    (x : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) :
    dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x))≤r ↔
      dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x)))≤r := by
  let o := commonRoot d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)
  have h0F : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) o))≤r := by
    change dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftedAreaRoot (starData d (finiteChildCode t)) GF)≤r
    simpa only [dist_self] using hr.le
  have h0I : dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) o)))≤r := by
    change dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftedAreaRoot (infiniteGraftedData d) GI)≤r
    simpa only [dist_self] using hr.le
  constructor
  · intro hx
    exact (actual_common_forward_distance_le d t h T ht GF GI r hr hF o x h0F hx).trans hx
  · intro hx
    exact (actual_common_inverse_distance_le d t h T ht GF GI r hr hI o x h0I hx).trans hx

/-- Actual ambient distances agree for every two common-region points in
the root ball. The proof uses both complete quotient chain metrics. -/
theorem actual_common_ball_distances
    (GF : GraftMetricRegularity (starData d (finiteChildCode t))) (GI : GraftMetricRegularity (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hF : ∀ z : GraftRawPoint (starData d (finiteChildCode t)), ActiveBelow d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF z))
    (hI : ∀ z : GraftRawPoint (infiniteGraftedData d), ActiveBelow d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) z.1 →
      3*r<dist (graftedAreaRoot (infiniteGraftedData d) GI) (graftProjection (infiniteGraftedData d) GI z))
    (x y : CommonRaw d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h))
    (hx : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x))≤r)
    (hy : dist (graftedAreaRoot (starData d (finiteChildCode t)) GF) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y))≤r) :
    dist (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) x)) (graftProjection (starData d (finiteChildCode t)) GF ((rawInclusion d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h)) y))=
      dist (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) x))) (graftProjection (infiniteGraftedData d) GI ((rawInclusion d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h)) ((rawEquiv d t h T ht) y))) := by
  have hxI := (actual_common_ball_membership d t h T ht GF GI r hr hF hI x).mp hx
  have hyI := (actual_common_ball_membership d t h T ht GF GI r hr hF hI y).mp hy
  exact le_antisymm
    (actual_common_inverse_distance_le d t h T ht GF GI r hr hI x y hxI hyI)
    (actual_common_forward_distance_le d t h T ht GF GI r hr hF x y hx hy)

end Prefix
end WP.V5.Brownian.BC.GraftCommonBall
