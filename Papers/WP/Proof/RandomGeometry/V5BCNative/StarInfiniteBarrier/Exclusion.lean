import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.Barrier

/-! Exact physical threshold from appSa: no discarded root-to-entry term,
no arbitrary midpoint=farthest assertion, no environmental ball conclusion. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarInfiniteBarrier
open Common VertexRoot FirstCut PairedSideHeight FiniteForestCodingProposal FiniteUniformRootMark DecorationPath
open WP.V5.Brownian.BC.Geometry

/-- The literal -6*r-2*ell_dec label threshold excludes every actual
point beyond the selected child edge from the ambient closed 3*r ball. -/
theorem actual_infinite_star_child_exclusion_at_route_length (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d)) (r : ℝ) (_hr : 0<r)
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1)
    (hL : incomingLabel ((infiniteGraftedData d).children p) v.val <
      -6*r-2*decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩) :
    3*r<dist (graftedAreaRoot (infiniteGraftedData d) G)
      (graftProjection (infiniteGraftedData d) G y) := by
  have hh : 3*r < -decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((infiniteGraftedData d).children p) v.val/2 := by linarith
  exact hh.trans_le ((le_max_right 0 _).trans
    (actual_infinite_star_child_barrier_at_route_length C F d hb ho G p v y hy))

theorem actual_infinite_star_child_exclusion (C : PriorFiniteForestBaseCodingTarget)
    (F : ClassicalFiniteGeometrySource) (d : InfiniteStarSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d)) (r : ℝ) (_hr : 0<r)
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1)
    (hL : incomingLabel ((infiniteGraftedData d).children p) v.val <
      -6*r-2*cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩) :
    3*r<dist (graftedAreaRoot (infiniteGraftedData d) G)
      (graftProjection (infiniteGraftedData d) G y) := by
  have hLength := (actual_decorationRouteLength_bounds d.1 d.2.1.1 d.2.1.2 hb.2.2 p).2
  exact actual_infinite_star_child_exclusion_at_route_length C F d hb ho G p v y r _hr hy
    (by linarith only [hL,hLength])


end WP.V5.Brownian.BC.StarInfiniteBarrier
