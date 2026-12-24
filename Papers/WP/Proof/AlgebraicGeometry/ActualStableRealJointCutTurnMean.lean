import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnLinear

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

def moved (A : V →L[ℝ] V) (b : V → Cov) (x : V) (s : ℝ) : Cov :=
  (b (linearTurn A s x)).comp (linearTurn A s)

def mean (A : V →L[ℝ] V) (b : V → Cov) (x : V) : Cov :=
  ∫ s in (0 : ℝ)..1, moved A b x s

theorem moved_smooth (t : ℝ) (hb : ContDiffAt ℝ ∞ b (linearTurn A t x)) :
    ContDiffAt ℝ ∞ (fun z : V × ℝ => moved A b z.1 z.2) (x,t) := by
  have h : ContDiffAt ℝ ∞ (fun z : V × ℝ => linearTurn A z.2) (x,t) :=
    contDiffAt_const.add (contDiffAt_snd.smul contDiffAt_const)
  exact (hb.comp (x,t) (h.clm_apply contDiffAt_fst)).clm_comp h

theorem mean_smooth (ho : IsOpen U) (hx : x ∈ U)
    (hb : ∀ y ∈ U, ∀ t, ContDiffAt ℝ ∞ b (linearTurn A t y)) :
    ContDiffAt ℝ ∞ (mean A b) x :=
  (period_smooth (fun z => moved A b z.1 z.2) ho (fun y hy t => moved_smooth t
    (hb y hy t))).contDiffAt (ho.mem_nhds hx)

theorem moved_continuous (hb : ∀ t, ContDiffAt ℝ ∞ b (linearTurn A t x)) :
    Continuous (moved A b x) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (moved_smooth t (hb t)).continuousAt.comp (f := fun s : ℝ => (x,s)) (by fun_prop)

theorem mean_apply (hb : Continuous (moved A b x)) (v : V) :
    mean A b x v = ∫ s in (0 : ℝ)..1, moved A b x s v := by
  let e : (Cov) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  exact (e.intervalIntegral_comp_comm (hb.intervalIntegrable 0 1)).symm

theorem unit_mean (h : ∀ v, A (A v) = 0) (hb : Continuous (moved A b x))
    (hn : ∀ t, b (linearTurn A t x) (A (linearTurn A t x)) = 1) :
    mean A b x (A x) = 1 := by
  rw [mean_apply hb]
  have he (t : ℝ) : moved A b x t (A x) = 1 := by
    rw [moved, ContinuousLinearMap.comp_apply, ← turn_speed h, hn]
  simp [he]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
