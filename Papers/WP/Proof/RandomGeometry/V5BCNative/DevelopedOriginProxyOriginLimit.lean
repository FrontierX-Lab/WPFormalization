import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyWidthAtMinimum
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyEq70
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginLeafHorocycleDistance
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyLabelMinimum

/-! Original (73): the actual origin horocycle is at a vanishing
scaled distance from the leaf nearest the limiting label-minimum time. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open Set Filter Asymptotics
open scoped unitInterval Topology UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving.Joint

/-- The exact (66) quantity on the original nearest leaf is the
physical origin-to-unit-leaf horocycle infimum on the same surface. -/
theorem actual_finite_origin_leaf_proxy_formula_at_nearest
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (u : I) :
    let N := t.val.1.numLeaves
    let R := F.realize t
    let T := actualFiniteContourLeafTimes N t
    let j := nearestLeafIndex T u
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    letI : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
    ∃ i : Fin (N+1), (R.leafLabels i).val.val = finitePhysicalLeafAddressAt t j ∧
      sInf {p : ℝ | ∃ x ∈ cuspUnitHorocycle R.cusps ⟨N+1,by omega⟩,
        ∃ y ∈ cuspUnitHorocycle R.cusps ⟨i.val,by omega⟩, p = dist x y} =
        Real.log (finiteOriginPeriod t R)+actualFiniteContourLeafLabel t j/2 := by
  intro N R T j Γ
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  obtain ⟨v,hv,hvAddr⟩ := finitePhysicalLeafAddressAt_leaf t j
  obtain ⟨i,hi⟩ := R.leafLabels.surjective ⟨v,hv⟩
  have hAddr : (R.leafLabels i).val.val = finitePhysicalLeafAddressAt t j :=
    (congrArg (fun z : {v : Vertex (.inl t.val) // IsLeaf (.inl t.val) v} => z.val.val) hi).trans hvAddr
  have h := actual_finite_origin_leaf_horocycle_distance t R hN i
  have hLabel : incomingLabel (.inl t.val) (R.leafLabels i).val = actualFiniteContourLeafLabel t j := by
    simp only [incomingLabel,actualFiniteContourLeafLabel,hAddr]
  rw [←hLabel]
  exact ⟨i,hAddr,h⟩

private theorem original_origin_leaf_distance_nonneg
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (u : I) :
    let N := t.val.1.numLeaves
    let T := actualFiniteContourLeafTimes N t
    0 ≤ Real.log (finiteOriginPeriod t (F.realize t))+
      actualFiniteContourLeafLabel t (nearestLeafIndex T u)/2 := by
  intro N T
  let R := F.realize t
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let : MetricSpace (OrbitSurface Γ) := metricSpaceFromSpecification Γ R.geometry.orbitGeometry
  obtain ⟨i,_,h⟩ := actual_finite_origin_leaf_proxy_formula_at_nearest F t hN u
  rw [←h]
  apply Real.sInf_nonneg
  rintro _ ⟨_,_,_,_,rfl⟩
  exact dist_nonneg

/-- Original (73) along any common ordinary label coupling. The same
origin-to-leaf horocycle distance is scaled by the original (N+1)
normalization. The selected finite leaf is the original nearest visit
to the Borel limiting label-minimum time. -/
theorem original_finite_origin_near_limiting_label_minimum
    (F : ClassicalFiniteGeometrySource) (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop)
    (hGood : ∀ᶠ n in atTop, OriginalFiniteContourPathGood (tree n).val.1.numLeaves (tree n))
    (Z : C(ℝ,ℝ))
    (hLabels : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |(((tree n).val.1.numLeaves:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n) s-Z s| < ε) :
    let N (n : ℕ) := (tree n).val.1.numLeaves
    let T (n : ℕ) := actualFiniteContourLeafTimes (N n) (tree n)
    let m := originalContourLabelFirstMinimum Z
    Tendsto (fun n => ((N n:ℝ)+1)^(-(1/4:ℝ)) *
      (Real.log (finiteOriginPeriod (tree n) (F.realize (tree n)))+
        actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) m)/2)) atTop (𝓝 0) := by
  intro N T m
  let x (n : ℕ) := (N n:ℝ)+1
  let a (n : ℕ) := (x n)^(-(1/4:ℝ))
  let v (n : ℕ) := actualFiniteContourLeafLabel (tree n) (nearestLeafIndex (T n) m)
  let L (n : ℕ) := finiteOriginPeriod (tree n) (F.realize (tree n))
  have hMin (u : I) : Z m ≤ Z u := originalContourLabelFirstMinimum_min Z u u.property
  have hV : Tendsto (fun n => a n*v n) atTop (𝓝 (Z m)) :=
    original_scaled_nearest_leaf_label_tendsto tree hSize hGood Z hLabels m
  have hX : Tendsto x atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop.comp hSize)
  have hA : Tendsto a atTop (𝓝 0) := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hPos (n : ℕ) : 0 < a n := by dsimp only [a,x,N]; positivity
  have hLog : Tendsto (fun n => a n*Real.log (x n)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hX).congr
    intro n
    have hx : 0 < x n := by dsimp only [x,N]; positivity
    change Real.log (x n)/(x n)^(1/4:ℝ) = (x n)^(-(1/4:ℝ))*Real.log (x n)
    rw [Real.rpow_neg hx.le,div_eq_mul_inv,mul_comm]
  have hBound : Tendsto (fun n => a n*(Real.log (2*Real.pi)+Real.log (x n))) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_add,mul_add] using (hA.mul_const (Real.log (2*Real.pi))).add hLog
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : 0 < ε/2 := half_pos hε
  filter_upwards [hGood,hLabels (ε/2) hε',hV.eventually (Iio_mem_nhds (show Z m < Z m+ε/2 by linarith)),
    hBound.eventually (Iio_mem_nhds hε')] with n hG hL hAt hUp
  have hN : 2 ≤ N n := hG.1
  have hValue : a n*v n < Z m + ε/2 := hAt
  let b := (Z m-ε/2)/a n
  have hEdge (k : Fin (finiteContourOppositeVisits (tree n).val).length) :
      b ≤ actualOppositeContourEdgeLabel (tree n) k.val := by
    let u := actualOppositeContourVisitMidpoint (tree n) k
    have hLabel := hL (unitInterval.symm u)
    change |a n*actualOppositeContourLabelValue (tree n) (unitInterval.symm (unitInterval.symm u))
      -Z (unitInterval.symm u)| < ε/2 at hLabel
    rw [unitInterval.symm_symm,actualOppositeContourLabelValue_at_midpoint] at hLabel
    apply (div_le_iff₀ (hPos n)).mpr
    have hC := (abs_lt.mp hLabel).1
    have hM := hMin (unitInterval.symm u)
    linarith only [hC,hM]
  have hGeo := original_finite_origin_log_width_of_edge_label_lower F (tree n) hN b hEdge
  have hGauged := mul_le_mul_of_nonneg_left hGeo (hPos n).le
  change a n*(Real.log (L n)+b/2) ≤ a n*Real.log (2*Real.pi*(N n:ℝ)) at hGauged
  have hB : a n*b = Z m-ε/2 := by dsimp only [b]; field_simp [(hPos n).ne']
  have hD : 0 < (N n:ℝ) := Nat.cast_pos.mpr ((show 0 < 2 by decide).trans_le hN)
  have hNLog : Real.log (2*Real.pi*(N n:ℝ)) ≤ Real.log (2*Real.pi)+Real.log (x n) := by
    rw [Real.log_mul (by positivity : 2*Real.pi ≠ 0) hD.ne']
    exact add_le_add le_rfl (Real.log_le_log hD (le_add_of_nonneg_right zero_le_one))
  have hFiniteLog := mul_le_mul_of_nonneg_left hNLog (hPos n).le
  have hSmall : a n*(Real.log (2*Real.pi)+Real.log (x n)) < ε/2 := hUp
  have hNonneg := original_origin_leaf_distance_nonneg F (tree n) hN m
  change 0 ≤ Real.log (L n)+v n/2 at hNonneg
  change dist (a n*(Real.log (L n)+v n/2)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg (hPos n).le hNonneg)]
  rw [mul_add,←mul_div_assoc,hB] at hGauged
  rw [mul_add,←mul_div_assoc]
  linarith only [hValue,hGauged,hFiniteLog,hSmall]

end WP.V5.Brownian.BC
