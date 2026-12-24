import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteForestBaseCoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.StarInfiniteBarrier.Exclusion

/-! Real consumers of the exact approved finite BASE coding input. The
point augmentation and all-chain infinite barriers are OWN proved bodies;
the previously explicit uninhabited coding parameter is now supplied. -/
noncomputable section
namespace WP.V5.Brownian.BC.ReviewedFiniteCoding
open Common VertexRoot FirstCut PairedSideHeight FiniteAnySidePriorProposal
open FiniteUniformRootMark DecorationPath
open WP.V5.Brownian.BC.Geometry

theorem actual_finite_forest_full_representation (d : FiniteForestSeed)
    (hb : BlobPatchCell d.1 d.2.1.1)
    (hc : ∀ p : BlackPort d.1,StrictAdmissible (Real.pi/2) (d.2.2 p).1 (d.2.2 p).2) :
    ∃ q : MarkedCode,StrictAdmissible 0 (forgetMark q).1 (forgetMark q).2 ∧
      FiniteMarkedForestRepresents q d :=
  StarInfiniteBarrier.actual_full_finite_coding Classical.published_finite_forest_base_coding d hb hc

theorem actual_infinite_star_child_barrier (F : ClassicalFiniteGeometrySource)
    (d : InfiniteStarSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d))
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1) :
    max 0 (-cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩-
      incomingLabel ((infiniteGraftedData d).children p) v.val/2)≤
      dist (graftedAreaRoot (infiniteGraftedData d) G)
        (graftProjection (infiniteGraftedData d) G y) :=
  StarInfiniteBarrier.actual_infinite_star_child_barrier Classical.published_finite_forest_base_coding
    F d hb ho G p v y hy

theorem actual_infinite_star_child_exclusion_at_route_length (F : ClassicalFiniteGeometrySource)
    (d : InfiniteStarSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1)
    (hL : incomingLabel ((infiniteGraftedData d).children p) v.val <
      -6*r-2*decorationRouteLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩) :
    3*r<dist (graftedAreaRoot (infiniteGraftedData d) G)
      (graftProjection (infiniteGraftedData d) G y) :=
  StarInfiniteBarrier.actual_infinite_star_child_exclusion_at_route_length Classical.published_finite_forest_base_coding
    F d hb ho G p v y r hr hy hL

theorem actual_infinite_star_child_exclusion (F : ClassicalFiniteGeometrySource)
    (d : InfiniteStarSeed) (hb : BlobPatchCell d.1 d.2.1.1)
    (ho : ∀ j : OtherPort d.1 d.2.2.1,
      StrictAdmissible (Real.pi/2) (d.2.2.2.1 j).1 (d.2.2.2.1 j).2)
    (G : GraftMetricRegularity (infiniteGraftedData d))
    (p : BlackPort d.1) (v : RealChildVertex ((infiniteGraftedData d).children p))
    (y : GraftRawPoint (infiniteGraftedData d)) (r : ℝ) (hr : 0<r)
    (hy : PortBelow (infiniteGraftedData d) p (v.val.val.getD []) y.1)
    (hL : incomingLabel ((infiniteGraftedData d).children p) v.val <
      -6*r-2*cutLength ⟨d.1,(d.2.1.1,d.2.1.2,p)⟩) :
    3*r<dist (graftedAreaRoot (infiniteGraftedData d) G)
      (graftProjection (infiniteGraftedData d) G y) :=
  StarInfiniteBarrier.actual_infinite_star_child_exclusion Classical.published_finite_forest_base_coding
    F d hb ho G p v y r hr hy hL

end WP.V5.Brownian.BC.ReviewedFiniteCoding
