import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopedUnique
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFamilyCover

/-! The trace integral and the Beltrami representative on the actual moving disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
open WP.Geometry.Prestable Pieces
open Collision (stable_succ dimension_succ)
open Physical.Liouville Pieces.Moving.FibreIntegral

namespace Surface

attribute [local instance] finiteType
variable {g n : ℕ} {hr : 2 < 2 * g + n}
variable {j : Index (families hr)} {x : Model (WP.dimension g n)}
    (S : System (Drop.forget hr) ((domains hr).curve j x))
    (hx : x ∈ (domains hr j).coordinates.domain)
    [Smooth ((domains hr).curve j x).prestable.projection]
    {φ ψ : Fin S.size → Model (WP.dimension g n) × ℂ → ℝ}

local notation "χ₀" => System.familyCover S (comparisons hr) hx (dimension_succ hr)
  (atlas hr) (atlas (stable_succ hr))

theorem actual_beltrami (h : Develops χ₀ φ) (h' : Develops χ₀ ψ) (i : Fin S.size)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) (S.disk i).small.r) (u : Model (WP.dimension g n)) :
    deformation (Hermitian.J (WP.dimension g n)) (φ i) u =ᶠ[𝓝 (x, z)] deformation (Hermitian.J
      (WP.dimension g n)) (ψ i) u := by
  exact beltrami_unique S (S.family_change (comparisons hr) hx
    (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))) h h' i hz u

theorem actual_trace (h : Develops χ₀ φ) (h' : Develops χ₀ ψ) :
    integrated χ₀ φ = integrated χ₀ ψ := by
  exact integrated_unique S (S.family_change (comparisons hr) hx
    (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))) (fun i _ hz => (S.motion
      (comparisons hr) hx (dimension_succ hr) (atlas hr) (atlas (stable_succ hr))).inner i hz) h h'

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
