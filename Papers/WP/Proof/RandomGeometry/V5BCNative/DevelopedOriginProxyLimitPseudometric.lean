import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource

/-! A uniform continuous limit of the original cross-horocycle proxies
is a pseudometric, by their fixed error from actual quotient distances. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter
open scoped unitInterval Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

local instance proxyLimitLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2

/-- The fixed two-unit discrepancy on the same actual quotient
vanishes under the original quarter-power scaling. Thus all
pseudometric properties pass to the uniform continuous proxy limit. -/
theorem original_actual_proxy_limit_pseudometric
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop) (D : C(I×I,ℝ))
    (hProxy : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (tree n).val.1.numLeaves (tree n)
          (unitInterval.symm s) (unitInterval.symm t) - D (s,t)| < ε) :
    (∀ s t : I, 0 ≤ D (s,t)) ∧ (∀ s : I, D (s,s) = 0) ∧
    (∀ s t : I, D (s,t) = D (t,s)) ∧ (∀ s t u : I, D (s,u) ≤ D (s,t) + D (t,u)) := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  let a (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  let l (n : ℕ) := finiteStrictLift F (tree n)
  let q (n : ℕ) (s : I) := WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n).group
    (actualFiniteContourLeaf (N n) (tree n) (unitInterval.symm s))
  have ha (n : ℕ) : 0 ≤ a n := by dsimp only [a,N]; positivity
  have hScl : Tendsto a atTop (𝓝 0) := by
    have hh := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
      (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hSize))
    simpa only [a,N,Function.comp_def,Nat.cast_add,Nat.cast_one] using hh
  have hScale : Tendsto (fun n => 2*a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hScl.const_mul (2:ℝ)
  have hL (s t : I) : Tendsto (fun n => a n * dist (q n s) (q n t)) atTop (𝓝 (D (s,t))) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hε' : 0 < ε/2 := half_pos hε
    have hVan : ∀ᶠ n in atTop, 2*a n < ε/2 := hScale.eventually (Iio_mem_nhds hε')
    filter_upwards [hVan,hProxy (ε/2) hε'] with n hV hP
    let b := actualFiniteContourProxyDistance F (N n) (tree n) (unitInterval.symm s) (unitInterval.symm t)
    have hError : |dist (q n s) (q n t) - b| ≤ 2 := by
      have h := actualFiniteContourProxyDistance_error F (N n) (tree n) (unitInterval.symm s) (unitInterval.symm t)
      have hD : dist (q n s) (q n t) = orbitDistance (finiteCofiniteGroup F (tree n)).val
          (actualFiniteContourLeaf (N n) (tree n) (unitInterval.symm s))
          (actualFiniteContourLeaf (N n) (tree n) (unitInterval.symm t)) :=
        lift_distance (finiteCofiniteGroup F (tree n)).val (l n) _ _
      rw [hD]
      exact h
    have hBound : |a n*dist (q n s) (q n t)-a n*b| ≤ 2*a n := by
      rw [←mul_sub,abs_mul,abs_of_nonneg (ha n),mul_comm (2:ℝ)]
      exact mul_le_mul_of_nonneg_left hError (ha n)
    have hClose : |a n*b-D (s,t)| < ε/2 := hP s t
    rw [Real.dist_eq]
    refine (abs_sub_le _ (a n*b) _).trans_lt ?_
    linarith only [hBound,hClose,hV]
  refine ⟨?_,?_,?_,?_⟩
  · intro s t
    exact ge_of_tendsto' (hL s t) (fun n => mul_nonneg (ha n) dist_nonneg)
  · intro s
    have h : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (D (s,s))) := by
      simpa only [dist_self,mul_zero] using hL s s
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro s t
    apply tendsto_nhds_unique ?_ (hL t s)
    exact (hL s t).congr fun n => by rw [dist_comm]
  · intro s t u
    apply le_of_tendsto_of_tendsto' (hL s u) ((hL s t).add (hL t u))
    intro n
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (dist_triangle _ _ _) (ha n)

end WP.V5.Brownian.BC
