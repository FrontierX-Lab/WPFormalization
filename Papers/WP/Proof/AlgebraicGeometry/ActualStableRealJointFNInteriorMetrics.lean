import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNInteriorChern

/-! Cotangent and logarithmic Hermitian metrics on the actual smooth subatlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


namespace SmoothCurves

local notation "R" => comparisons hr

def cotangent (k : Fin n) : OpenComplexLineFrames (diagram R) := by
  let _ := finiteType hr
  exact Pieces.line R k

def cotangentChern (k : Fin n) (h : Hermitian.Metric (line hr (cotangent hr k))) :
    Interior hr ((charts hr).X.line k ((charts hr).frames k)) := by
  let _ := finiteType hr
  change Interior hr ((realMarked R).line k (realFrames R k))
  rw [← change_real R]
  exact chern hr (cotangent hr k) h (change_holomorphic R k)

structure Metrics where
  logarithmic : Hermitian.Metric (line hr (detLine R (frames hr)))
  marked : ∀ k, Hermitian.Metric (line hr (cotangent hr k))

def onInterior (M : OpenComplexLineFrames (diagram R)) (h : Hermitian.Metric M) :
    Hermitian.Metric (line hr M) where
  normSq := h.normSq
  positive i x hx := h.positive i x (valid_sub hr i hx)
  smooth i := (h.smooth i).mono (valid_sub hr i)
  compatible a x hx := h.compatible a x hx.1

def referenceMetrics : Metrics hr where
  logarithmic := onInterior hr _ ((cutoffs hr).detMetric R (frames hr))
  marked k := by
    let _ := finiteType hr
    exact onInterior hr _ ((cutoffs hr).metric R k)

namespace Metrics

variable {hr} (U : Metrics hr)

def connections : Connections hr where
  logarithmic := chern hr _ U.logarithmic (detFactor_analytic (comparisons hr) (frames hr))
  marked k := cotangentChern hr k (U.marked k)

def curvature (L : Fin n → ℝ) := U.connections.curvature L

def gauge (L : Fin n → ℝ) (H : Height hr) := (U.connections.potential L).gauge H

theorem limit_eq (L : Fin n → ℝ) (H : Height hr) (i : Idx) {x : V}
    (h : x ∈ smoothOpen hr i) :
    (U.gauge L H).limit L i x = U.curvature L i x :=
  ((U.connections.potential L).limit_eq H i h).trans (U.connections.derivative L i h)

end Metrics

end SmoothCurves
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
