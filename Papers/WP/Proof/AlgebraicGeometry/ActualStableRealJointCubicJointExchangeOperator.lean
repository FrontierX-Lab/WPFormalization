import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointExchangePath
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionMass
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakWeight

/-! Exchange two trace partitions against a continuous scalar top density. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces Forget Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
open Physical OpenSmoothChartArrows MeasureTheory WP.External
open Physical.SmoothCurves Physical.Boundary Weak
open Sparse

namespace Drop.MeasuredCut

variable {g n d N M : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d} (R : P.Pairs)
local notation "D" => realDiagram R
local notation "V" => RealModel d

theorem scalar_exchange (U : FiniteCover P N) (U' : FiniteCover P M)
    (F : Index Y → V → ℝ) (hc : ∀ i, ∀ x ∈ (D).chart i, ContinuousAt (F i) x)
    (h : ∀ (e : Arrow R) (x : V), x ∈ (D).overlap e →
      F e.i x = (fderiv ℝ ((D).arrow e) x).det * F e.j ((D).arrow e x)) :
    (∑ l, ∫ y, (U.normalized R l).realWeight y * F (U.piece l).target y) =
      ∑ l, ∫ y, (U'.normalized R l).realWeight y * F (U'.piece l).target y := by
  let Ω : IntegralOperator (D) :=
    { val := fun i χ y => χ y * F i y
      sum := by
        intro J hJ i x hx χ η hχ he
        rw [he.self_of_nhds, Finset.sum_mul]
      shift := by
        intro e x hx ψ hψ
        change ψ ((D).arrow e x) * F e.i x = _ * (ψ _ * F e.j _)
        rw [h e x hx, mul_left_comm]
      compact := by
        intro i χ hχ hcχ hi
        exact ⟨Physical.Weak.weighted ⟨hχ,hcχ,hi⟩ (hc i), fun _ hy =>
          subset_tsupport χ (left_ne_zero_of_mul hy)⟩ }
  have he := (U'.tracePartition R).exchange_sum (U.tracePartition R)
    (FiniteCover.exchange R U' U) Ω
  dsimp only [Ω] at he
  simp only [one_mul] at he
  exact he

end Drop.MeasuredCut
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
