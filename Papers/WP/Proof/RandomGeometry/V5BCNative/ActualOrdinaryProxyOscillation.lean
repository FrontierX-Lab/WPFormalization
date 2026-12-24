import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginFiniteProxyOrdinaryBound
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyNearestTimesLimit

/-! Uniform oscillation bounds for the original scaled physical proxy
before identifying its limiting kernel. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set Filter Asymptotics
open scoped unitInterval UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Brownian.TangentCoding WP.V5.Local WP.V5.Local.Representation
open WP.V5.Task2.CriticalMoving.Joint

/-- The two-unit representative error gives the four-argument
variation estimate for the same actual unit horocycles. -/
theorem actual_finite_proxy_quadrilateral (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (s u v w : I) :
    |actualFiniteContourProxyDistance F n t s u - actualFiniteContourProxyDistance F n t v w| ≤
      actualFiniteContourProxyDistance F n t s v + actualFiniteContourProxyDistance F n t u w + 8 := by
  let Γ := (finiteCofiniteGroup F t).val
  let L := finiteStrictLift F t
  let _ : DiscreteTopology L.group := WP.V5.Stage1.CoherentLift.classicalLift_discrete (Deck Γ) Γ.property.2
  let q (a : I) := WP.Geometry.HyperbolicModel.OrbitSurface.projection L.group
    (actualFiniteContourLeaf n t a)
  let d := actualFiniteContourProxyDistance F n t
  have hD (i j : I) : dist (q i) (q j) =
      orbitDistance Γ (actualFiniteContourLeaf n t i) (actualFiniteContourLeaf n t j) :=
    lift_distance Γ L _ _
  have hE (i j : I) : |dist (q i) (q j)-d i j| ≤ 2 := by
    rw [hD]
    exact actualFiniteContourProxyDistance_error F n t i j
  have hA := abs_sub_le (d s u) (dist (q s) (q u)) (d v w)
  have hB := abs_sub_le (dist (q s) (q u)) (dist (q v) (q w)) (d v w)
  have hK : |dist (q s) (q u)-dist (q v) (q w)| ≤ dist (q s) (q v)+dist (q u) (q w) :=
    dist_dist_dist_le _ _ _ _
  have hS : |d s u-dist (q s) (q u)| ≤ 2 := abs_sub_comm (d s u) _ ▸ hE s u
  have hV := hE v w
  have hX := (abs_le.mp (hE s v)).2
  have hY := (abs_le.mp (hE u w)).2
  linarith only [hA,hB,hK,hS,hV,hX,hY]

/-- Explicit scaled modulus for the two contour arguments. The bound
uses the genuine nearest visits and the actual contour label error. -/
theorem actual_finite_ordinary_proxy_oscillation
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (hN : 2 ≤ t.val.1.numLeaves) (Z : C(ℝ,ℝ)) (δ : ℝ) (hδ : 0 ≤ δ)
    (s u v w : I) :
    let N := t.val.1.numLeaves
    let a := ((N:ℝ)+1)^(-(1/4:ℝ))
    let τ := nearestLeafTime (actualFiniteContourLeafTimes N t)
    let d (x y : I) := a*actualFiniteContourProxyDistance F N t x y
    (∀ r : I, |a*actualOrdinaryContourLabelValue t r-Z r| ≤ δ) →
      |d s u-d v w| ≤
        (circleLabelCost 1 Z (τ s) (τ v)+circleLabelCost 1 Z (τ u) (τ w))/2+
          4*δ+a*(4*Real.log (N:ℝ)+28) := by
  intro N a τ d hA
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have h₁ := actual_finite_ordinary_proxy_upper_at_nearest_leaves F t hN Z Z.continuous δ hδ s v hA
  have h₂ := actual_finite_ordinary_proxy_upper_at_nearest_leaves F t hN Z Z.continuous δ hδ u w hA
  have hQ := mul_le_mul_of_nonneg_left (actual_finite_proxy_quadrilateral F N t s u v w) ha
  change |a*actualFiniteContourProxyDistance F N t s u-a*actualFiniteContourProxyDistance F N t v w| ≤ _
  rw [←mul_sub,abs_mul,abs_of_nonneg ha]
  calc
    _ ≤ a*(actualFiniteContourProxyDistance F N t s v+actualFiniteContourProxyDistance F N t u w+8) := hQ
    _ ≤ _ := by
      change d s v ≤ circleLabelCost 1 Z (τ s) (τ v)/2+2*δ+a*(2*Real.log (N:ℝ)+10) at h₁
      change d u w ≤ circleLabelCost 1 Z (τ u) (τ w)/2+2*δ+a*(2*Real.log (N:ℝ)+10) at h₂
      dsimp only [d] at h₁ h₂
      linarith only [h₁,h₂]

private theorem circleLabelCost_diagonal (Z : C(ℝ,ℝ)) (s : I) :
    circleLabelCost 1 Z s s = 0 := by
  have hs : (s:ℝ) ∈ Icc 0 (s:ℝ) ∪ Icc (s:ℝ) 1 := Or.inl ⟨s.property.1,le_rfl⟩
  have hb : BddBelow (Z '' (Icc 0 (s:ℝ) ∪ Icc (s:ℝ) 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image Z.continuous).bddBelow
  have hm := csInf_le hb (mem_image_of_mem Z hs)
  change Z s+Z s-2 * max (sInf (Z '' uIcc (s:ℝ) s))
    (sInf (Z '' (Icc 0 (min (s:ℝ) s) ∪ Icc (max (s:ℝ) s) 1))) = 0
  rw [uIcc_self,image_singleton,csInf_singleton,min_self,max_self,max_eq_left hm]
  ring

private theorem circleLabelCost_small_near_diagonal (Z : C(ℝ,ℝ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ ρ > (0:ℝ), ∀ s u : I, dist s u < ρ → circleLabelCost 1 Z s u < ε := by
  let c (p : I×I) := circleLabelCost 1 Z p.1 p.2
  have hc : Continuous c := (continuous_circleLabelCost 1).comp (continuous_const.prodMk continuous_id)
  obtain ⟨ρ,hρ,h⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  refine ⟨ρ,hρ,fun s u hs => ?_⟩
  have hD : dist (s,u) (s,s) < ρ := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
    exact hs
  have hC := h hD
  change dist (circleLabelCost 1 Z s u) (circleLabelCost 1 Z s s) < ε at hC
  rw [circleLabelCost_diagonal,Real.dist_eq,sub_zero,abs_of_nonneg (circleLabelCost_nonneg 1 Z Z.continuous s u)] at hC
  exact hC

theorem scaled_original_proxy_log_error_tendsto (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => ((N n:ℝ)+1)^(-(1/4:ℝ))*(4*Real.log ((N n:ℝ)+1)+28)) atTop (𝓝 0) := by
  let x (n : ℕ) := (N n:ℝ)+1
  let a (n : ℕ) := (x n)^(-(1/4:ℝ))
  have hx : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hN)
  have ha : Tendsto a atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hx
  have hlog : Tendsto (fun n => a n*Real.log (x n)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hx).congr
    intro n
    have h : 0 ≤ x n := by dsimp [x]; positivity
    change Real.log (x n)/(x n)^(1/4:ℝ) = (x n)^(-(1/4:ℝ))*Real.log (x n)
    rw [Real.rpow_neg h,div_eq_mul_inv,mul_comm]
  have h := (hlog.const_mul (4:ℝ)).add (ha.mul_const (28:ℝ))
  simpa only [zero_mul,mul_zero,zero_add,mul_add,←mul_assoc,mul_comm (4:ℝ)] using h

/-- The original scaled step-proxy has an eventual uniform modulus
on both time coordinates on every good cofinal original extraction. -/
theorem actual_ordinary_proxy_eventual_uniform_oscillation
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    let d (n : ℕ) (p : I×I) := ((N n:ℝ)+1)^(-(1/4:ℝ)) *
      actualFiniteContourProxyDistance F (N n) (tree n) p.1 p.2
    ∀ ε > (0:ℝ), ∃ r > (0:ℝ), ∀ᶠ n in atTop, ∀ p q : I×I,
      dist p q < r → |d n p-d n q| < ε := by
  intro N d ε hε
  obtain ⟨ρ,hρ,hSmall⟩ := circleLabelCost_small_near_diagonal Z (ε/4) (by positivity)
  let a (n : ℕ) := ((N n:ℝ)+1)^(-(1/4:ℝ))
  let mesh (n : ℕ) := 8*((N n:ℝ)+1)^(-(7/8:ℝ))
  have hX : Tendsto (fun n => (N n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize)
  have hMesh : Tendsto mesh atTop (𝓝 0) := by
    simpa only [mesh,Function.comp_apply,mul_zero] using
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/8)).comp hX).const_mul (8:ℝ)
  refine ⟨ρ/3,by positivity,?_⟩
  filter_upwards [hGood,hLabels (ε/16) (by positivity),
    hMesh.eventually (Iio_mem_nhds (show 0 < ρ/3 by positivity)),
    (scaled_original_proxy_log_error_tendsto N hSize).eventually
      (Iio_mem_nhds (show 0 < ε/4 by positivity))] with n hG hL hM hE
  intro p q hpq
  let τ := nearestLeafTime (actualFiniteContourLeafTimes (N n) (tree n))
  have hτ (s : I) : dist (τ s) s ≤ mesh n :=
    original_nearest_leaf_time_error_of_contour_branch (tree n) s hG.1 (lt_of_not_ge hG.2.2.2)
  have hClose (s u : I) (h : dist s u < ρ/3) : dist (τ s) (τ u) < ρ := by
    have hM' : mesh n < ρ/3 := hM
    have hs := hτ s
    have hu := hτ u
    have ht := dist_triangle4 (τ s) s u (τ u)
    rw [dist_comm u (τ u)] at ht
    linarith only [h,hs,hu,ht,hM']
  have hCoords := max_lt_iff.mp (show max (dist p.1 q.1) (dist p.2 q.2) < ρ/3 by simpa only [Prod.dist_eq] using hpq)
  have hV := actual_finite_ordinary_proxy_oscillation F (tree n) hG.1 Z (ε/16)
    (by positivity) p.1 p.2 q.1 q.2 (fun s => (hL s).le)
  have hS₁ := hSmall _ _ (hClose _ _ hCoords.1)
  have hS₂ := hSmall _ _ (hClose _ _ hCoords.2)
  have hNpos : 0 < (N n:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le hG.1)
  have hLog : Real.log (N n:ℝ) ≤ Real.log ((N n:ℝ)+1) :=
    Real.log_le_log hNpos (le_add_of_nonneg_right zero_le_one)
  have ha : 0 ≤ a n := by dsimp [a]; positivity
  have hP := mul_le_mul_of_nonneg_left (show 4*Real.log (N n:ℝ)+28 ≤
    4*Real.log ((N n:ℝ)+1)+28 by linarith only [hLog]) ha
  change |d n p-d n q| ≤ (circleLabelCost 1 Z (τ p.1) (τ q.1)+
    circleLabelCost 1 Z (τ p.2) (τ q.2))/2+4*(ε/16)+a n*(4*Real.log (N n:ℝ)+28) at hV
  change a n*(4*Real.log ((N n:ℝ)+1)+28) < ε/4 at hE
  linarith only [hV,hS₁,hS₂,hP,hE,hε]

end WP.V5.Brownian.BC
