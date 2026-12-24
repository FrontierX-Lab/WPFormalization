import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryLocalArea
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBoundaryHeightStrict

/-! All boundary points share a common height for domination of truncated top densities. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical


open ContinuousAlternatingMap
namespace Boundary


open Pieces Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves Physical.Liouville
open scoped Real

variable {hr} {i : Index (families hr)} {x : RealModel (WP.dimension g n)}
  {N : Scalar hr 0}
local notation "V" => RealModel (WP.dimension g n)
local notation "d₀" => WP.dimension g n
local notation "J" => SmoothCurves.rotation d₀
local notation "Ψ" => (N.metrics.connections.potential 0)

theorem area (h : 2 < 2 * g + n) {m : ℕ} (W : (domains h).FiniteCover m)
    (P : Scalar h 0) (hp : ∀ i, ∀ x ∈ smoothOpen h i, Semipositive P i x)
    (hb : ∀ i, ∀ p ∈ (charts h).C.chart i, p ∉ smoothOpen h i →
      ∃ B : ℝ, ∀ᶠ x in 𝓝 p, x ∈ smoothOpen h i → ‖P.value i x‖ ≤ B) :
    ∃ H : Height h, ∀ i, ∀ p ∈ (W.piece i).realSupport, p ∉ smoothOpen h (W.piece i).target →
      (P.metrics.gauge 0 H).AreaBound 0 (W.piece i).target p := by
  obtain ⟨H,hH⟩ := height_potential_strict h W
  refine ⟨H,fun i p hu hn => ?_⟩
  obtain ⟨s,K,_,hs⟩ := hH i p hu
  obtain ⟨D,hd⟩ := hb _ p ((W.piece i).inside hu) hn
  exact local_area ((W.piece i).inside hu) (hp _) H hd hs


end Boundary

end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
