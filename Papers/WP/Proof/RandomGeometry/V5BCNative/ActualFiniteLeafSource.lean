import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourVisitTimes
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel

/-! Actual Borel nearest-contour leaf points for the finite WP source.
The projected core and the original strict finite norm use the same
coherent lift and the very same original unit cusp projection. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane MatrixGroups unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian.BC.CodeCoordinates WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  WP.V5.Stage1.CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact WP.V5.Stage1.CoherentLift.lift_free _ (finiteStrictLift F t)

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

/-- The original visit time for each labeled leaf of the finite height
process, with the implicit root at the first endpoint. -/
def actualFiniteContourLeafTimes (n : ℕ) (t : StrictFiniteTree 0) (i : Fin (n+1)) : I :=
  finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i)

theorem measurable_actualFiniteContourLeafTimes (n : ℕ) (i : Fin (n+1)) :
    Measurable (fun t => actualFiniteContourLeafTimes n t i) :=
  measurable_finiteContourLeafVisitTime.comp
    (measurable_id.prodMk (measurable_finitePhysicalLeafAddressAt i))

private theorem actualFiniteContourLeafTimes_injective (t : StrictFiniteTree 0) :
    Function.Injective (actualFiniteContourLeafTimes t.val.1.numLeaves t) := by
  intro i j hij
  obtain ⟨v,_,hv⟩ := finitePhysicalLeafAddressAt_leaf t i
  obtain ⟨w,_,hw⟩ := finitePhysicalLeafAddressAt_leaf t j
  change finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t i) =
    finiteContourLeafVisitTime t.val (finitePhysicalLeafAddressAt t j) at hij
  rw [← hv,← hw] at hij
  have h := finiteContourLeafVisitTime_injective t.val hij
  apply finitePhysicalLeafAddressAt_injective t
  change finitePhysicalLeafAddressAt t i = finitePhysicalLeafAddressAt t j
  rw [← hv,← hw,h]

/-- Nearest visit time, interpreted as a point on the original physical
leaf unit horocycle. This is the representative used by the exact
strict finite conditional full-area kernel. -/
def actualFiniteContourLeaf (n : ℕ) (t : StrictFiniteTree 0) (s : I) : ℍ :=
  let i := nearestLeafIndex (actualFiniteContourLeafTimes n t) s
  finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t i)

theorem measurable_actualFiniteContourLeaf (n : ℕ) :
    Measurable (fun q : StrictFiniteTree 0 × I => actualFiniteContourLeaf n q.1 q.2) := by
  have hIndex := measurable_nearestLeafIndex
    (fun q : StrictFiniteTree 0 × I => actualFiniteContourLeafTimes n q.1) Prod.snd
    (fun i => (measurable_actualFiniteContourLeafTimes n i).comp measurable_fst) measurable_snd
  have hAddr : Measurable (fun q : StrictFiniteTree 0 × Fin (n+1) =>
      finitePhysicalLeafAddressAt q.1 q.2) :=
    measurable_from_prod_countable_left (fun i => measurable_finitePhysicalLeafAddressAt i)
  exact measurable_finiteLeafHorocycleRepresentative.comp
    (measurable_fst.prodMk (hAddr.comp (measurable_fst.prodMk hIndex)))

theorem actualFiniteContourLeaf_mem_core (F : ClassicalFiniteGeometrySource) (n : ℕ)
    (t : StrictFiniteTree 0) (s : I) :
    WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteStrictLift F t).group
      (actualFiniteContourLeaf n t s) ∈
      range (originalSphereUnitCuspProjection (finiteStrictLift F t).group) := by
  let i := nearestLeafIndex (actualFiniteContourLeafTimes n t) s
  obtain ⟨v,hv,hEq⟩ := finitePhysicalLeafAddressAt_leaf t i
  change WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteStrictLift F t).group
    (finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t i)) ∈ _
  rw [← hEq]
  exact actual_finite_leaf_rep_mem_retained_core t (F.realize t) (finiteStrictLift F t) v hv

/-- Each genuine leaf occurs at its own visit time, including the
implicit root, so the nearest-visit image gives every actual picked
representative required by the deterministic net. -/
theorem actualFiniteContourLeaf_range (n : ℕ) (t : StrictFiniteTree 0)
    (hn : t.val.1.numLeaves = n) (v : Vertex (.inl t.val)) (hv : IsLeaf (.inl t.val) v) :
    finiteLeafHorocycleRepresentative t v.val ∈ range (actualFiniteContourLeaf n t) := by
  subst n
  obtain ⟨i,hi⟩ := finitePhysicalLeafAddressAt_surj t v hv
  let A := actualFiniteContourLeafTimes t.val.1.numLeaves t
  have hNear := nearestLeafIndex_min A (A i) i
  have hTime : A i = A (nearestLeafIndex A (A i)) := by
    apply Subtype.ext
    simpa only [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] using hNear
  have hChoice : nearestLeafIndex A (A i) = i :=
    (actualFiniteContourLeafTimes_injective t hTime).symm
  refine ⟨A i,?_⟩
  change finiteLeafHorocycleRepresentative t (finitePhysicalLeafAddressAt t (nearestLeafIndex A (A i))) = _
  rw [hChoice,hi]

/-- A uniform finite net on an event of asymptotic probability one
supplies the exact small-net field for the marked compact limit. The
fallback radius is the diameter of the same actual retained core. -/
theorem actualFiniteContourLeaf_uniform_net_in_probability_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (size : ℕ → ℕ)
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (good : ∀ n, Set (Ω n))
    (hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0)) :
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((size n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    Tendsto (fun n => s n * B n) atTop (𝓝 0) →
    (∀ n w, w ∈ good n → ∀ x ∈ X n w,
      ∃ t, dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
        (actualFiniteContourLeaf (size n) (tree n w) t)) ≤ B n) →
    ∃ η : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ η n w) ∧
      (∀ n w (x : SLOrbitSurface (l n w).group), x ∈ X n w →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (actualFiniteContourLeaf (size n) (tree n w) t)) ≤ η n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0) := by
  classical
  intro l s X hScale hNet
  have hs (n : ℕ) : 0 ≤ s n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let η (n : ℕ) (w : Ω n) := s n * (if w ∈ good n then B n else diam (X n w))
  refine ⟨η,?_,?_,?_⟩
  · intro n w
    apply mul_nonneg (hs n)
    split_ifs
    · exact hB n
    · exact diam_nonneg
  · intro n w x hx
    by_cases hw : w ∈ good n
    · obtain ⟨t,ht⟩ := hNet n w hw x hx
      refine ⟨t,?_⟩
      rw [show η n w = s n * B n from congrArg (s n * ·) (ite_eq_left hw)]
      exact mul_le_mul_of_nonneg_left ht (hs n)
    · refine ⟨0,?_⟩
      rw [show η n w = s n * diam (X n w) from congrArg (s n * ·) (ite_eq_right hw)]
      have hCompact : IsCompact (X n w) :=
        original_sphere_retained_isCompact (l n w).group (finiteStrictLift_area_ne_top F (tree n w))
      exact mul_le_mul_of_nonneg_left
        (dist_le_diam_of_mem hCompact.isBounded hx (actualFiniteContourLeaf_mem_core F (size n) (tree n w) 0)) (hs n)
  · intro ε hε
    have hEventually : ∀ᶠ n in atTop, P n {w | ε < η n w} ≤ P n (good n)ᶜ := by
      filter_upwards [hScale.eventually (Iio_mem_nhds hε)] with n hn
      apply measure_mono
      intro w hw
      change ¬ w ∈ good n
      intro h
      change ε < s n * (if w ∈ good n then B n else diam (X n w)) at hw
      rw [ite_eq_left h] at hw
      exact (not_lt_of_ge (le_of_lt hn)) hw
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hGood (Eventually.of_forall fun _ => bot_le) hEventually


/-- The natural-size core leaf net. -/
theorem actualFiniteContourLeaf_uniform_net_in_probability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (B : ℕ → ℝ) (hB : ∀ n, 0 ≤ B n) (good : ∀ n, Set (Ω n))
    (hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0)) :
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    Tendsto (fun n => s n * B n) atTop (𝓝 0) →
    (∀ n w, w ∈ good n → ∀ x ∈ X n w,
      ∃ t, dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
        (actualFiniteContourLeaf n (tree n w) t)) ≤ B n) →
    ∃ η : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ η n w) ∧
      (∀ n w (x : SLOrbitSurface (l n w).group), x ∈ X n w →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (actualFiniteContourLeaf n (tree n w) t)) ≤ η n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0) := by
  exact actualFiniteContourLeaf_uniform_net_in_probability_along_sizes P id F tree B hB good hGood

/-- Realize the original Y.13 small-net field once the two published BC
bounds hold on a common strict finite source event. The points, radius
errors and cutoff carrier here are the exact fields used by the finite
marked weak law. Outside the good event the actual compact diameter
supplies a finite radius. -/
theorem actualFiniteContourLeaf_net_in_probability
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (d e : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n) (he : ∀ n, 0 ≤ e n)
    (good : ∀ n, Set (Ω n))
    (hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0))
    (hSize : ∀ n w, w ∈ good n → (tree n w).val.1.numLeaves = n) :
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    let H (n : ℕ) (w : Ω n) (j : Fin ((tree n w).val.1.numLeaves+2))
        (x : SLOrbitSurface (l n w).group) :=
      WP.V5.Task2.CriticalMoving.Joint.liftForward (finiteCofiniteGroup F (tree n w)).val
          (l n w) x ∈ cuspUnitHorocycle (F.realize (tree n w)).cusps j
    Tendsto (fun n => s n * (d n + e n + 2)) atTop (𝓝 0) →
    (∀ n w, w ∈ good n → ∀ x ∈ X n w, ∃ j y, H n w j y ∧ dist x y ≤ d n) →
    (∀ n w, w ∈ good n →
      ∃ (j : Fin ((tree n w).val.1.numLeaves+1)) (u v : SLOrbitSurface (l n w).group),
        H n w ⟨(tree n w).val.1.numLeaves+1,by omega⟩ u ∧
          H n w ⟨j.val,by omega⟩ v ∧ dist u v ≤ e n) →
    ∃ η : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ η n w) ∧
      (∀ n w (x : SLOrbitSurface (l n w).group), x ∈ X n w →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (actualFiniteContourLeaf n (tree n w) t)) ≤ η n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0) := by
  intro l s X H hScale hDensity hOrigin
  have hB (n : ℕ) : 0 ≤ d n + e n + 2 := by
    have := hd n
    have := he n
    linarith
  refine actualFiniteContourLeaf_uniform_net_in_probability P F tree (fun n => d n+e n+2) hB
    good hGood hScale ?_
  intro n w hw x hx
  let R := F.realize (tree n w)
  obtain ⟨j,hj⟩ := actual_finite_leaf_representatives_net (tree n w) R (l n w) (d n) (e n)
    (hDensity n w hw) (hOrigin n w hw) x hx
  obtain ⟨t,ht⟩ := actualFiniteContourLeaf_range n (tree n w) (hSize n w hw)
    (R.leafLabels j).val (R.leafLabels j).property
  refine ⟨t,?_⟩
  rwa [ht]

/-- The original unscaled proxy horocycle at the nearest visit, on the
same physical finite quotient. Its definition uses the original leaf
chart rather than a choice of atlas enumeration. -/
def actualFiniteContourHorocycle (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (s : I) : Set (SLOrbitSurface (finiteStrictLift F t).group) :=
  let i := nearestLeafIndex (actualFiniteContourLeafTimes n t) s
  let B := chartAt (.inl t.val) (finitePhysicalLeafAddressAt t i)
  range (fun x : ℝ => WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteStrictLift F t).group
    (B • (⟨⟨x,1⟩,by norm_num⟩ : ℍ)))

private theorem actualFiniteContourHorocycle_eq_label (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (s : I) :
    ∃ j : Fin (t.val.1.numLeaves+1), actualFiniteContourHorocycle F n t s =
      liftForward (finiteCofiniteGroup F t).val (finiteStrictLift F t) ⁻¹'
        cuspUnitHorocycle (F.realize t).cusps ⟨j.val,by omega⟩ := by
  let i := nearestLeafIndex (actualFiniteContourLeafTimes n t) s
  let R := F.realize t
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let Q := actualFiniteContourHorocycle F n t s
  let B := chartAt (.inl t.val) (finitePhysicalLeafAddressAt t i)
  obtain ⟨v,hv,hEq⟩ := finitePhysicalLeafAddressAt_leaf t i
  obtain ⟨j,hj⟩ := R.leafLabels.surjective ⟨v,hv⟩
  have hV : (R.leafLabels j).val = v := congrArg Subtype.val hj
  have hChart : B = R.geometry.atlas.chart (R.leafLabels j).val := by
    dsimp only [B]
    rw [← hEq,← hV,actual_chart_eq_chartAt]
  have hQ : range (fun x : ℝ => projection Γ (B • (⟨⟨x,1⟩,by norm_num⟩ : ℍ))) =
      cuspUnitHorocycle R.cusps ⟨j.val,by omega⟩ := by
    rw [hChart]
    exact finite_leaf_actual_unit_horocycle t R j
  refine ⟨j,?_⟩
  change Q = liftForward Γ l ⁻¹' cuspUnitHorocycle R.cusps _
  rw [← hQ]
  apply Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨x,rfl⟩
  · intro y hy
    obtain ⟨x,hx⟩ := hy
    refine ⟨x,(liftForward_bijective Γ l).injective ?_⟩
    exact hx

/-- BC's literal infimum of original cross-horocycle distances evaluated
at the two nearest physical leaf visits. -/
def actualFiniteContourProxyDistance (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (s u : I) : ℝ :=
  sInf {d | ∃ x ∈ actualFiniteContourHorocycle F n t s,
    ∃ y ∈ actualFiniteContourHorocycle F n t u, d = dist x y}

theorem actualFiniteContourProxyDistance_error (F : ClassicalFiniteGeometrySource)
    (n : ℕ) (t : StrictFiniteTree 0) (s u : I) :
    |orbitDistance (finiteCofiniteGroup F t).val
        (actualFiniteContourLeaf n t s) (actualFiniteContourLeaf n t u) -
      actualFiniteContourProxyDistance F n t s u| ≤ 2 := by
  let l := finiteStrictLift F t
  let Γ := (finiteCofiniteGroup F t).val
  let X (v : I) := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    (actualFiniteContourLeaf n t v)
  have hRep (v : I) : X v ∈ actualFiniteContourHorocycle F n t v := ⟨0,rfl⟩
  obtain ⟨i,hi⟩ := actualFiniteContourHorocycle_eq_label F n t s
  obtain ⟨j,hj⟩ := actualFiniteContourHorocycle_eq_label F n t u
  have hS := hRep s
  have hU := hRep u
  rw [hi] at hS
  rw [hj] at hU
  have hD : dist (X s) (X u) = orbitDistance Γ (actualFiniteContourLeaf n t s) (actualFiniteContourLeaf n t u) :=
    lift_distance Γ l _ _
  rw [← hD,actualFiniteContourProxyDistance,hi,hj]
  exact actual_labelled_unit_horocycle_proxy_distance_error (F.realize t).cusps l
    ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ (X s) (X u) hS hU

private theorem actual_leaf_scale_tendsto_zero :
    Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- Convert the published uniform convergence of the original proxy on
its common Brownian source into the exact Y.13 distortion field for the
actual nearest-visit representatives. The added error is only the two
fixed unit-horocycle radii in the old scale. -/
theorem actualFiniteContourLeaf_distortion_of_proxy
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (err : ∀ n, Ω n → ℝ) :
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let bm (n : ℕ) (w : Ω n) (t u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) t u).toReal
    (∀ n w t u, |s n * actualFiniteContourProxyDistance F n (tree n w) t u - bm n w t u| ≤ err n w) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < err n w}) atTop (𝓝 0)) →
    ∃ δ : ∀ n, Ω n → ℝ, (∀ n w, 0 ≤ δ n w) ∧
      (∀ n w t u, |s n * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf n (tree n w) t) (actualFiniteContourLeaf n (tree n w) u) -
        bm n w t u| ≤ δ n w) ∧
      ∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0) := by
  intro s bm hProxy hErr
  have hs (n : ℕ) : 0 ≤ s n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  let δ (n : ℕ) (w : Ω n) := err n w + 2 * s n
  refine ⟨δ,?_,?_,?_⟩
  · intro n w
    exact add_nonneg ((abs_nonneg _).trans (hProxy n w 0 0)) (by positivity [hs n])
  · intro n w t u
    let a := orbitDistance (finiteCofiniteGroup F (tree n w)).val
      (actualFiniteContourLeaf n (tree n w) t) (actualFiniteContourLeaf n (tree n w) u)
    let b := actualFiniteContourProxyDistance F n (tree n w) t u
    have hBound := actualFiniteContourProxyDistance_error F n (tree n w) t u
    calc
      |s n * a - bm n w t u| ≤ |s n * a - s n * b| + |s n * b - bm n w t u| :=
        abs_sub_le _ _ _
      _ ≤ s n * 2 + err n w := by
        rw [← mul_sub,abs_mul,abs_of_nonneg (hs n)]
        exact add_le_add (mul_le_mul_of_nonneg_left hBound (hs n)) (hProxy n w t u)
      _ = δ n w := by dsimp only [δ]; ring
  · intro ε hε
    have hScale : Tendsto s atTop (𝓝 0) := actual_leaf_scale_tendsto_zero
    have hSmall : Tendsto (fun n => 2 * s n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hScale.const_mul (2:ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (hErr (ε/2) (by positivity)) (Eventually.of_forall fun _ => bot_le)
    filter_upwards [hSmall.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with n hn
    apply measure_mono
    intro w hw
    change ε < err n w + 2 * s n at hw
    change ε/2 < err n w
    have hN : 2 * s n < ε/2 := hn
    linarith only [hN,hw]

/-- The distance from the actual full-area point to its representative
is bounded by the original nearest horocycle distance plus one. -/
theorem actualFiniteContourLeaf_distance_le_horocycle_distance_add_one
    (F : ClassicalFiniteGeometrySource) (n : ℕ) (t : StrictFiniteTree 0) (s : I) (z : ℍ) :
    orbitDistance (finiteCofiniteGroup F t).val z (actualFiniteContourLeaf n t s) ≤
      infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection (finiteStrictLift F t).group z)
        (actualFiniteContourHorocycle F n t s) + 1 := by
  let Γ := (finiteCofiniteGroup F t).val
  let l := finiteStrictLift F t
  let x := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group z
  let y := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (actualFiniteContourLeaf n t s)
  let H := actualFiniteContourHorocycle F n t s
  have hy : y ∈ H := ⟨0,rfl⟩
  have hDist : dist x y = orbitDistance Γ z (actualFiniteContourLeaf n t s) :=
    lift_distance Γ l _ _
  rw [← hDist]
  suffices h : dist x y - 1 ≤ infDist x H by
    change dist x y ≤ infDist x H + 1
    linarith only [h]
  obtain ⟨j,hj⟩ := actualFiniteContourHorocycle_eq_label F n t s
  apply (le_infDist ⟨y,hy⟩).mpr
  intro v hv
  have hy' : liftForward Γ l y ∈ cuspUnitHorocycle (F.realize t).cusps ⟨j.val,by omega⟩ := by
    change y ∈ actualFiniteContourHorocycle F n t s at hy
    rwa [hj] at hy
  have hv' : liftForward Γ l v ∈ cuspUnitHorocycle (F.realize t).cusps ⟨j.val,by omega⟩ := by
    change v ∈ actualFiniteContourHorocycle F n t s at hv
    rwa [hj] at hv
  have hV := actual_labelled_unit_horocycle_dist_le_one (F.realize t).cusps l ⟨j.val,by omega⟩ v y hv' hy'
  linarith only [hV,dist_triangle x v y]

/-- BC's annealed estimate for the distance to the nearest physical unit
horocycle yields the exact actual Y.13 area-to-representative field,
on the same finite tree and joint normalized full-area kernel. -/
theorem actualFiniteContourLeaf_near_of_horocycle_distance
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (F : ClassicalFiniteGeometrySource) (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (contourTime : ∀ n, Ω n × ℍ → I) (hTime : ∀ n, Measurable (contourTime n)) :
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes n (tree n w)
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (measurable_actualFiniteContourLeafTimes n i).comp (hTree n))
      (contourTime n) (hTime n)
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let D (n : ℕ) (w : Ω n × (I × ℍ)) :=
      infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection
          (finiteStrictLift F (tree n w.1)).group w.2.2)
        (actualFiniteContourHorocycle F n (tree n w.1) w.2.1)
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < s n * D n w}) atTop (𝓝 0)) →
    ∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < s n *
      orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf n (tree n w.1) w.2.1)}) atTop (𝓝 0) := by
  intro Γ hΓ times ρ _ s D hNear ε hε
  have hs : Tendsto s atTop (𝓝 0) := actual_leaf_scale_tendsto_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (hNear (ε/2) (by positivity)) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hs.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity))] with n hn
  apply measure_mono
  intro w hw
  have hz := actualFiniteContourLeaf_distance_le_horocycle_distance_add_one F n (tree n w.1) w.2.1 w.2.2
  change orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf n (tree n w.1) w.2.1) ≤ D n w + 1 at hz
  have hScale : 0 ≤ s n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have h := mul_le_mul_of_nonneg_left hz hScale
  change ε < s n * orbitDistance (Γ n w.1).val w.2.2 (actualFiniteContourLeaf n (tree n w.1) w.2.1) at hw
  change ε/2 < s n * D n w
  have hS : s n < ε/2 := hn
  rw [mul_add,mul_one] at h
  linarith only [h,hS,hw]

end WP.V5.Brownian.BC.WPQStarClassCoupling
