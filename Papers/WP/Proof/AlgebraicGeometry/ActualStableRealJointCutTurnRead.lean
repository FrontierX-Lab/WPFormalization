import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnCovector
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutProfile

/-! Invariant connections on the finite-dimensional length and twist chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology Filter MeasureTheory Set
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open ComplexEtale Boundary
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint

variable {d : ℕ}
local notation "V" => RealModel d

variable {A : RealModel d →L[ℝ] RealModel d}
    {b : RealModel d → RealModel d →L[ℝ] ℝ} {x : RealModel d} {U : Set (RealModel d)}
local notation "Cov" => V →L[ℝ] ℝ

local notation "Met" => V →L[ℝ] (Cov)
variable {Q : RealModel d → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ}

def connection (i : Fin d) (Q : V → Met) :=
  flat (mean (generatorAt i) (covector (generatorAt i) Q))

theorem connection_read (i : Fin d) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, ∀ s, linearTurn (generatorAt i) s y ∈ U)
    (hQ : ∀ y ∈ U, ContDiffAt ℝ ∞ Q y)
    (hn : ∀ y ∈ U, 0 < Q y (generatorAt i y) (generatorAt i y))
    (hi : ∀ y ∈ U, ∀ u v, Q (linearTurn (generatorAt i) 1 y)
      (linearTurn (generatorAt i) 1 u) (linearTurn (generatorAt i) 1 v) = Q y u v) :
    ContDiffAt ℝ ∞ (connection i Q) x ∧ connection i Q x ![generatorAt i x] = 1 ∧
      ∀ v, extDeriv (connection i Q) x ![generatorAt i x,v] = 0 := by
  have hz := generatorAt_pair i i
  exact averaged_connection hz ho hx
    (fun y hy t => covector_regular (hQ _ (hf _ hy t)) (hn _ (hf _ hy t)))
    (fun y hy t => covector_unit (hn _ (hf _ hy t)))
    (moved_periodic hz (fun t => hi _ (hf _ hx t)))

theorem connection_density (i : Fin d) (ho : IsOpen U) (hx : x ∈ U)
    (hf : ∀ y ∈ U, ∀ s, linearTurn (generatorAt i) s y ∈ U)
    (hQ : ∀ y ∈ U, ContDiffAt ℝ ∞ Q y)
    (hn : ∀ y ∈ U, 0 < Q y (generatorAt i y) (generatorAt i y))
    (hi : ∀ y ∈ U, ∀ u v, Q (linearTurn (generatorAt i) 1 y)
      (linearTurn (generatorAt i) 1 u) (linearTurn (generatorAt i) 1 v) = Q y u v)
    {a δ : ℝ} (hδ : 0 < δ) :
    liouville (waistForm d +
      extDeriv (fun y => correction a δ (waistMoment i y) • connection i Q y) x) =
      factor a δ (waistMoment i x) * liouville (waistForm d +
        correction a δ (waistMoment i x) • extDeriv (connection i Q) x) := by
  obtain ⟨hs,ht,hd⟩ := connection_read i ho hx hf hQ hn hi
  rw [cut_density (moment_deriv i x).differentiableAt (hs.differentiableAt (by simp))
    ht hd (moment_contraction i x) (correction_deriv hδ a _), add_sub_cancel]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
