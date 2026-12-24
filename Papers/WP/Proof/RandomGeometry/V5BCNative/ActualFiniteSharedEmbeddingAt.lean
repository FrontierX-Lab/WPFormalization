import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereActualCommonEmbedding

/-! The single common metric on the actual strict finite source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Metric ProbabilityTheory
open scoped Topology ENNReal NNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot WP.V5.Brownian.Classical.ConditionalTransport
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.CompleteFiniteType

local instance strictCommonLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance strictCommonLiftFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact CoherentLift.lift_free _ (finiteStrictLift F t)

local instance strictCommonLiftCusps (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

/-- The actual original strict surface and its Brownian code embed into
one metric for the full and projected physical area laws, and use the
same original raw area root. The leaf distortion is expressed in the
original effective orbit metric. -/
theorem actual_finite_shared_area_root_embedding_at
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) (code : LifetimeLabelPaths)
    (u : I) (a₀ : ℍ) (s : ℝ) (hs : 0 < s) (leaf : I → ℍ)
    (η δ r a : ℝ) (hη : 0 ≤ η) (hδ : 0 ≤ δ) (hr : 0 < r) (ha : 0 ≤ a) :
    let Γ := (finiteStrictLift F t).group
    let π := OrbitSurface.projection Γ
    let o := π a₀
    let T := originalSphereUnitCuspProjection Γ
    let X := originalSphereScaledFullPointedMeasured Γ o s hs
    let C := originalSphereScaledTrimPointedMeasured Γ o (finiteStrictLift_area_ne_top F t) s hs
    let Y := originalMeasuredSphereLimitAt cWP actual_cWP_pos code u
    let p : I → Y := unitContourProjection code
    let z : I → X := fun b => π (leaf b)
    (∀ b, z b ∈ range T) →
    (∀ x ∈ range T, ∃ j, s * dist x (π (leaf j)) ≤ η) →
    (∀ i j, |s * orbitDistance (finiteCofiniteGroup F t).val (leaf i) (leaf j) -
      cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) i j).toReal| ≤ δ) →
    ∀ (μ : Measure (I × X)) (time : I × X → I),
    μ.map Prod.snd = X.measure → μ.map Prod.fst = (volume : Measure I) →
    (let cost (w : I × X) := dist w.2 (T w.2) + dist w.2 (z (time w)) +
        dist (p (time w)) (p w.1)
     μ {w | a < cost w} ≤ ENNReal.ofReal a) →
    ∃ m : MetricSpace (X ⊕ Y),
      let _ : MetricSpace (X ⊕ Y) := m
      let _ : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      let _ : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
      let l : X → X ⊕ Y := Sum.inl
      let f : Y → X ⊕ Y := Sum.inr
      let j : C → X ⊕ Y := fun q => l q.val
      let κ := δ/2+r
      Isometry l ∧ Isometry f ∧ Isometry j ∧
      (∀ b, dist (l (z b)) (f (p b)) = κ) ∧
      j C.root = l X.root ∧
      hausdorffDist (range j) (range f) ≤ η+κ + dist X.root (T X.root) ∧
      dist (j C.root) (f Y.root) ≤ dist X.root (z (time (u,X.root))) +
        dist (p (time (u,X.root))) Y.root + dist X.root (T X.root) + κ ∧
      levyProkhorovDist (X.measure.map l) (Y.measure.map f) ≤ a+κ ∧
      levyProkhorovDist (C.measure.map j) (Y.measure.map f) ≤ a+κ := by
  intro Γ π o T X C Y p z hKeep hNet hDist μ time hRaw hU hBad
  have hNet₀ : ∀ x : X, x ∈ range T → ∃ i, dist x (z i) ≤ η := by
    intro x hx
    obtain ⟨i,hi⟩ := hNet x hx
    exact ⟨i,hi⟩
  have hDist₀ (i j : I) : |dist (z i) (z j) - dist (p i) (p j)| ≤ δ := by
    have hOrbit : dist (z i) (z j) =
        s * orbitDistance (finiteCofiniteGroup F t).val (leaf i) (leaf j) := by
      change s * dist (π (leaf i)) (π (leaf j)) = _
      congr 1
      change Metric.infDist (leaf i) (MulAction.orbit (finiteStrictLift F t).group (leaf j)) = _
      rw [WP.V5.Task2.CriticalMoving.Joint.lift_orbit (finiteCofiniteGroup F t).val
        (finiteStrictLift F t)]
      rfl
    have hCode : dist (p i) (p j) =
        cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) i j).toReal := rfl
    rw [hOrbit,hCode]
    exact hDist i j
  exact original_finite_sphere_shared_area_root_embedding Γ (finiteStrictLift_area_ne_top F t)
    s cWP hs actual_cWP_pos code u o z hKeep η δ r a hη hδ hr ha hNet₀ hDist₀ μ time hRaw hU hBad

end WP.V5.Brownian.BC.WPQStarClassCoupling
