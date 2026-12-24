import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTransferSection

/-! Read the restriction of the lifted second collision on the first divisor. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff
open ComplexEtale Pieces Forget Forget.Descent
open Collision (stable_succ)

namespace Transfer

open Drop Physical OpenSmoothChartArrows MeasureTheory WP.External
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "R₁" => comparisons hr₁
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "Z₁" => realDiagram R₁
local notation "V₀" => cover hr
local notation "T₀" => markedProjection hr
local notation "d₀" => WP.dimension g (n + 1)

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open WP.External.TopPairing
local notation "J₀" => Index (families hr₁)
local notation "V" => RealModel d₀
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "A₁" => Cutoffs.connection (FiniteCover.cutoffs (fullCover hr)) (R₁)

open Function
local notation "Z" => (0 : Fin n → ℝ)

def correction (j : Fin n) (ε t : ℝ) :=
  lifted hr (t • (-cotangentForm (localized hr j ε)))

theorem ambient_one {i j : Fin n} (h : i ≠ j) (x : ℝ) :
    ambientForm hr j (update Z i x) =
      (2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) +
        (x ^ 2 / 2) • cotangentForm (sourceConnections hr i.succ) := by
  unfold ambientForm
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨h,Finset.mem_univ i⟩),
    update_self]
  intro k _ hk
  simp [update_of_ne hk]

set_option synthInstance.maxHeartbeats 160000 in
-- Resolve the graded quotient structures for the two rings.
set_option maxHeartbeats 1500000 in
-- The canonical charts and their smaller open domains carry different ring instances.
theorem open_at {i j : Fin n} (h : i ≠ j) (ε t x : ℝ) :
    atBase hr₁ i.succ (correction hr j ε t) (x ^ 2 / 2) =
      lifted hr (capForm hr j (update Z i x) t ε 0) := by
  have hz : capExact (Y₀) 0 = 0 := Subtype.ext (map_zero _)
  rw [atBase,capForm,hz,add_zero,ambient_one hr h,map_add,map_add,map_smul,
    map_smul,lifted_log,lifted_psi,correction]
  exact add_right_comm _ _ _

set_option synthInstance.maxHeartbeats 160000 in
-- Identify the actual integral on the original and restricted chart domains.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring and finite covers on the same graded quotient.
theorem read_at {i j : Fin n} (h : i ≠ j) (ε t x : ℝ) :
    actualIntegral hr₁ (atBase hr₁ i.succ (correction hr j ε t) (x ^ 2 / 2) ^ d₀) /
      (d₀).factorial = capVolume hr j (update Z i x) t := by
  rw [open_at hr h]
  refine (congrArg (· / ((d₀).factorial : ℝ))
    (lift_integral hr (capForm hr j (update Z i x) t ε 0))).trans ?_
  rw [cap_form_class,capVolume]
  exact congrArg (fun d : ℕ => IC (capClass hr j (update Z i x) t ^ d) / d.factorial)
    (Collision.dimension_succ hr)

end Transfer

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
