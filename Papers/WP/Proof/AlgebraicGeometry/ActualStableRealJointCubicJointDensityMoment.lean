import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointDensityProjection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointMomentPhysical

/-! Integrate every joint physical moment on the same measured atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function Physical Drop.MeasuredCut
open Graft PairList Sweep Physical.Surgery Physical.Weak
open Cutting WP.Analysis.DifferentialPolynomials

variable {g n m : ℕ} (hg : 3 ≤ g)

section Joint

local notation "S₀" => root hg (n + m)

def jointTest (A : Pairs (S₀) m) (k : Fin m → ℕ) (s : Fin m → ℝ) (x : (S₀).Q) :=
  ∏ i, iteratedDeriv (k i + 1) (rise (s i))
    (pairMoment (A (i,false)).val (A (i,true)).val x)

theorem jointTest_integrable (A : Pairs (S₀) m) (k : Fin m → ℕ) (s : Fin m → ℝ) :
    Integrable (jointTest hg A k s) (S₀).ν := by
  let : IsFiniteMeasure (S₀).ν := ⟨by
    rw [measure_volume]
    exact (actualWPModuliMeasure_finite _ _ _ (S₀).hs (S₀).hp).lt_top⟩
  let M (x : (S₀).Q) (i : Fin m) := pairMoment (A (i,false)).val (A (i,true)).val x
  let f (z : Fin m → ℝ) := ∏ i, iteratedDeriv (k i + 1) (rise (s i)) (z i)
  have hm : Measurable M := Measurable.of_eval (fun _ => measurable_pairMoment _ _)
  have hf : Continuous f := continuous_finsetProd Finset.univ fun i _ =>
    (order_rise_smooth (s i) (k i + 1)).continuous.comp (continuous_apply i)
  obtain ⟨c,hc⟩ := (isCompact_Icc (a := (0 : Fin m → ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  refine (integrable_const c).mono' (hf.measurable.comp hm).aestronglyMeasurable ?_
  filter_upwards with x
  exact hc (M x) ⟨fun _ => (pairMoment_bounds _ _ x).1, fun _ => (pairMoment_bounds _ _ x).2⟩

end Joint

local notation "S₀" => root hg (n + 2)

theorem joint_moment_density {hr : 2 < 2 * g + (n + 1)} {t : Fin (n + 1)} {a : ℝ}
    (K : Drop.MeasuredCut hr t a) (hN : GoodPotential (ComplexEtale.Collision.stable_succ hr) K.N)
    (A : Pairs (S₀) 2) (k : Fin 2 → ℕ) (s : Fin 2 → ℝ) :
    (∀ l, Integrable (K.projectedDensity (jointTest (n := n) (m := 2) hg A k s) l)) ∧
    jointMoment (n := n) (m := 2) hg A k s =
      ∑ l, ∫ y, K.projectedDensity (jointTest (n := n) (m := 2) hg A k s) l y :=
  K.projection_integral hN (jointTest_integrable (n := n) (m := 2) hg A k s)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
