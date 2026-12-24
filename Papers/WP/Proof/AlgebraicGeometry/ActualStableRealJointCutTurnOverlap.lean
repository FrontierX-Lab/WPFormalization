import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnTransition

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

variable {B : RealModel d →L[ℝ] RealModel d}
    {f : RealModel d → RealModel d}


local notation "Metric₁" => RealModel d → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ
variable {Q R : RealModel d → RealModel d →L[ℝ] RealModel d →L[ℝ] ℝ}

theorem moved_change (ha : ∀ v, A (A v) = 0) (hb : ∀ v, B (B v) = 0)
    (hf : DifferentiableAt ℝ f x)
    (hg : ∀ s, DifferentiableAt ℝ f (linearTurn A s x))
    (ht : ∀ s, ∀ᶠ y in 𝓝 x, f (linearTurn A s y) = linearTurn B s (f y))
    (hQ : ∀ s u v, let y := linearTurn A s x
      R (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) = Q y u v) (s : ℝ) (v : V) :
    moved B (covector B R) (f x) s (fderiv ℝ f x v) =
      moved A (covector A Q) x s v := by
  have he (t : ℝ) := (ht t).self_of_nhds
  have hu := transition_generator hf he
  have hv := transition_derivative hf (hg s) (ht s)
  have hd : fderiv ℝ f (linearTurn A s x) (A (linearTurn A s x)) =
      B (f (linearTurn A s x)) := by
    rw [turn_speed ha, hv, hu, he, turn_speed hb]
  simp only [moved,ContinuousLinearMap.comp_apply]
  rw [← he,← hv]
  exact covector_change _ hd (hQ s) _

theorem connection_overlap (i j : Fin d)
    (hf : DifferentiableAt ℝ f x)
    (hg : ∀ s, DifferentiableAt ℝ f (linearTurn (generatorAt i) s x))
    (ht : ∀ s, ∀ᶠ y in 𝓝 x, f (linearTurn (generatorAt i) s y) =
      linearTurn (generatorAt j) s (f y))
    (hQ : ∀ s u v, let y := linearTurn (generatorAt i) s x
      R (f y) (fderiv ℝ f y u) (fderiv ℝ f y v) = Q y u v)
    (hl : ∀ t, let y := linearTurn (generatorAt i) t x
      ContDiffAt ℝ ∞ Q y ∧ 0 < Q y (generatorAt i y) (generatorAt i y))
    (hr : ∀ t, let y := linearTurn (generatorAt j) t (f x)
      ContDiffAt ℝ ∞ R y ∧ 0 < R y (generatorAt j y) (generatorAt j y)) (v : V) :
    connection j R (f x) ![fderiv ℝ f x v] = connection i Q x ![v] := by
  simp only [connection,flat_apply]
  rw [mean_apply (moved_continuous (fun t => covector_regular (hr t).1 (hr t).2)),
    mean_apply (moved_continuous (fun t => covector_regular (hl t).1 (hl t).2))]
  exact intervalIntegral.integral_congr fun t _ => moved_change (generatorAt_pair i i)
    (generatorAt_pair j j) hf hg ht hQ t v

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
