import Papers.WP.Proof.Local.MarkedSignedCoupling
import Papers.WP.Proof.Local.MarkedSignedMeasurable
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelInterpolation

/-! Interpolation of the physical signed labels using the original ordinary clock net. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

open private ordinaryClockEmbedding from
  Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLabelInterpolation

local instance : MeasurableSpace C(I, ℝ) := borel _
local instance : BorelSpace C(I, ℝ) := ⟨rfl⟩

def signedPath (N : ℕ) (t : FiniteTree) : C(I, ℝ) :=
  (ordinaryClockNetInterpolation N (fun p => signedValue N t p.1)).comp ordinaryClockEmbedding

theorem signedPath_strict (N : ℕ) (t : StrictFiniteTree 0) :
    signedPath N t.val = continuousActualOrdinaryLabelPath N t := by
  unfold signedPath continuousActualOrdinaryLabelPath
  simp only [signedValue,finiteSignedLabelVisitValue_eq_actualOrdinaryContourLabelValue,signedScale]

theorem measurable_signedPath (N : ℕ) : Measurable (signedPath N) := by
  let : MeasurableSpace C(I × I, ℝ) := borel _
  let : BorelSpace C(I × I, ℝ) := ⟨rfl⟩
  let up (g : C(I × I, ℝ)) := g.comp ordinaryClockEmbedding
  have hUp : Continuous up := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [NNReal.coe_one,one_mul]
    exact (ContinuousMap.dist_le (dist_nonneg : 0 ≤ dist f g)).mpr
      (fun s => ContinuousMap.dist_apply_le_dist (ordinaryClockEmbedding s))
  exact hUp.measurable.comp (measurable_ordinaryClockNetInterpolation N
    (fun t p => signedValue N t p.1) (fun p => measurable_signedValue N p.1))

theorem signedPath_near {N : ℕ} {t : FiniteTree} {r v : ℝ}
    (ht : t ∈ signedGood N r v) (hn : 1 / ((N : ℝ) + 1) ≤ r) (x : I) :
    |signedPath N t x - signedValue N t x| ≤ v := by
  apply ordinary_clock_net_interpolation_error N (fun p => signedValue N t p.1) v _
    (ordinaryClockEmbedding x)
  exact fun p q h => ht.2 _ _
    (((show dist p.1 q.1 ≤ dist p q by rw [Prod.dist_eq]; exact le_max_left _ _)).trans
      (h.le.trans hn))

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
