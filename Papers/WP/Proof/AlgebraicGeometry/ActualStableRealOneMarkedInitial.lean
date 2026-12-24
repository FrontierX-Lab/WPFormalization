import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedDensity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedLimit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealPureIdentification

/-! Reduction of the genus-one initial value to the cotangent frame scaling law.
The weights used in the limit count the actual marked arrows in the stable atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))

open Pieces Filter
open scoped _root_.Topology ContDiff
variable (f : Frame)

open MeasureTheory WeierstrassProjective
local notation "h₁" => (show 2 < 2 * (1 : ℕ) + 1 from by decide)

theorem mixed_of_scaling (h : Scaling f) :
    Joint.actualMixed h₁ 0 (fun _ => 1) = 1 / 24 := by
  let R := normalizedPairs (fullPieces f)
  have eq := limit_sum f R _ _ (power_integrable 2 (by decide))
    (power_integrable 3 (by decide)) (Joint.actualMixed h₁ 0 (fun _ => 1)) (by
      intro n
      have e := actual_density h₁ R h (exhaustion f n)
      rw [Fin.sum_univ_two] at e
      exact e)
  rw [eq, power_integral 2 (by decide)]
  norm_num

theorem initial_of_scaling (h : Scaling f) : Joint.geometricPsi 1 [1] = 1 / 24 := by
  have e := Joint.geometricPsi_ofFn h₁ (fun _ => 1)
  simpa [List.ofFn_succ] using e.trans (mixed_of_scaling f h)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
