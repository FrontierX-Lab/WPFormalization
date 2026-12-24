import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteSharedEmbeddingAt
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCoupledGridLimit

/-! The explicit retained-side correspondence on the original strict
finite surfaces and the original Brownian quotient. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology UpperHalfPlane unitInterval MatrixGroups ENNReal ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw WP.V5.MeasuredGeometry
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.MeasuredReroot WP.Geometry.HyperbolicModel

attribute [local instance] strictCommonLiftDiscrete strictCommonLiftFree strictCommonLiftCusps

/-- This is the original relation defined by the retained core and the
distance to the corresponding actual leaf horocycle representative.
It is onto both carriers and has the exact (2η+δ) distortion bound. -/
theorem actual_finite_core_correspondence
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (code : LifetimeLabelPaths) (a : ℍ) (s : ℝ) (hs : 0 < s)
    (leaf : I → ℍ) (η δ : ℝ) (hη : 0 ≤ η) :
    let Γ := (finiteStrictLift F t).group
    let π := OrbitSurface.projection Γ
    let X := originalSphereScaledFullPointedMeasured Γ (π a) s hs
    let Y := originalMeasuredSphereLimitAt cWP actual_cWP_pos code 0
    let K : Set X := range (originalSphereUnitCuspProjection Γ)
    let z : I → X := fun i => π (leaf i)
    let p : I → Y := unitContourProjection code
    (∀ i, z i ∈ K) →
    (∀ x : OrbitSurface Γ, x ∈ K → ∃ i,
      s * @dist (OrbitSurface Γ) (OrbitSurface.instMetricSpace Γ).toDist x (π (leaf i)) ≤ η) →
    (∀ i j, |s * orbitDistance (finiteCofiniteGroup F t).val (leaf i) (leaf j) -
      cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) i j).toReal| ≤ δ) →
    let R := finiteSphereCoreRelation (X := X) (Y := Y) K z p η
    Prod.fst '' R = K ∧ Prod.snd '' R = univ ∧
      ∀ a : X × Y, a ∈ R → ∀ b : X × Y, b ∈ R → |dist a.1 b.1 - dist a.2 b.2| ≤ 2*η+δ := by
  intro Γ π X Y K z p hKeep hNet hDist R
  have hp : Function.Surjective p := finiteCodeProjection_surjective 1 code.1 code.2
  apply finite_sphere_core_correspondence_distortion (X := X) (Y := Y) K z p hp η δ hη hKeep
  · intro x hx
    obtain ⟨i,hi⟩ := hNet x hx
    refine ⟨i,?_⟩
    change s * @dist (OrbitSurface Γ) (OrbitSurface.instMetricSpace Γ).toDist x (π (leaf i)) ≤ η
    exact hi
  · intro i j
    have hPhys :
        dist (π (leaf i)) (π (leaf j)) =
          orbitDistance (finiteCofiniteGroup F t).val (leaf i) (leaf j) :=
      WP.V5.Task2.CriticalMoving.Joint.lift_distance (finiteCofiniteGroup F t).val
        (finiteStrictLift F t) (π (leaf i)) (π (leaf j))
    change |s * dist (π (leaf i)) (π (leaf j)) -
      cWP * (chainEDistance (finiteTreeSame 1 code.1) (finiteCost 1 code.2) i j).toReal| ≤ δ
    rw [hPhys]
    exact hDist i j

/-- The explicit correspondence and its distortion on the original
retained and Brownian carriers of one finite sample. -/
def OriginalFiniteCoreCorrespondenceBounds
    (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (code : LifetimeLabelPaths) (s : ℝ) (hs : 0 < s)
    (leaf : I → ℍ) (η δ : ℝ) : Prop :=
  let Γ := (finiteStrictLift F t).group
  let π := OrbitSurface.projection Γ
  let X := originalSphereScaledFullPointedMeasured Γ (π (leaf 0)) s hs
  let Y := originalMeasuredSphereLimitAt cWP actual_cWP_pos code 0
  let K : Set X := range (originalSphereUnitCuspProjection Γ)
  let z : I → X := fun u => π (leaf u)
  let p : I → Y := unitContourProjection code
  let R := finiteSphereCoreRelation (X := X) (Y := Y) K z p η
  Prod.fst '' R = K ∧ Prod.snd '' R = univ ∧
    ∀ a : X × Y, a ∈ R → ∀ b : X × Y, b ∈ R → |dist a.1 b.1 - dist a.2 b.2| ≤ 2*η+δ

/-- Along each actual indexed finite coupling, the original explicit
relation exists on every realized surface. Both scales in its
distortion estimate tend to zero in probability. -/
theorem actual_finite_indexed_core_correspondence_of_contour_inputs
    (size : ℕ → ℕ) (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hSource : StrictFiniteBCIndexedContourLeafInputs size F S Ω P tree hTree) :
    let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
    let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
    ∃ (code : ∀ n, Ω n → LifetimeLabelPaths) (leaf : ∀ n, Ω n × I → ℍ)
      (η δ : ∀ n, Ω n → ℝ),
      (∀ n, Measurable (code n)) ∧ (∀ n, (P n).map (code n) = S.toMeasure) ∧
      (∀ n, Measurable (leaf n)) ∧
      (∀ n w, OriginalFiniteCoreCorrespondenceBounds F (tree n w) (code n w)
        (s n) (hs n) (fun t => leaf n (w,t)) (η n w) (δ n w)) ∧
      (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) := by
  intro s hs
  obtain ⟨code,_,_,leaf,η,δ,_,_,hCode,hLaw,hLeaf,hKeep,hη,_,_,_,hNet,hDist,hEta,hDelta⟩ := hSource
  refine ⟨code,leaf,η,δ,hCode,hLaw,hLeaf,?_,hEta,hDelta⟩
  intro n w
  exact actual_finite_core_correspondence F (tree n w) (code n w) (leaf n (w,0))
    (s n) (hs n) (fun t => leaf n (w,t)) (η n w) (δ n w) (hη n w)
    (hKeep n w) (hNet n w) (hDist n w)

/-- Every subsequence has the original explicit finite correspondence
along the published common further subsequence. -/
theorem actual_finite_core_correspondence_of_BC_coupled_leaf_grid_sources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (hBC : BCFiniteCoupledLeafGridSources F S) :
    ∀ (sub : ℕ → ℕ), StrictMono sub →
      ∃ (further : ℕ → ℕ), StrictMono further ∧
        ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)),
          let _ := mΩ
          let size n := sub (further n) + 1
          let s (n : ℕ) := ((size n+1:ℕ):ℝ)^(-(1/4:ℝ))
          let hs (n : ℕ) : 0 < s n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
          ∃ (P : ∀ n, Measure (Ω n)) (_ : ∀ n, IsProbabilityMeasure (P n))
            (tree : ∀ n, Ω n → StrictFiniteTree 0) (_ : ∀ n, Measurable (tree n))
            (code : ∀ n, Ω n → LifetimeLabelPaths) (leaf : ∀ n, Ω n × I → ℍ)
            (η δ : ∀ n, Ω n → ℝ),
            (∀ n, (P n).map (tree n) = strictFiniteBCTreeLaw (size n)) ∧
            (∀ n, Measurable (code n)) ∧ (∀ n, (P n).map (code n) = S.toMeasure) ∧
            (∀ n, Measurable (leaf n)) ∧
            (∀ n w, OriginalFiniteCoreCorrespondenceBounds F (tree n w) (code n w)
              (s n) (hs n) (fun t => leaf n (w,t)) (η n w) (δ n w)) ∧
            (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) ∧
            (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) := by
  intro sub hSub
  obtain ⟨further,hFurther,Ω,mΩ,hData⟩ :=
    strictFiniteBCFurtherSubsequenceSources_of_coupled_leaf_grid F S hBC sub hSub
  let _ := mΩ
  obtain ⟨P,hP,tree,hTree,hTreeLaw,hInputs⟩ := hData
  obtain ⟨code,leaf,η,δ,hCode,hCodeLaw,hLeaf,hRel,hEta,hDelta⟩ :=
    actual_finite_indexed_core_correspondence_of_contour_inputs
      (fun n => sub (further n)+1) F S Ω P tree hTree hInputs
  exact ⟨further,hFurther,Ω,mΩ,P,hP,tree,hTree,code,leaf,η,δ,hTreeLaw,hCode,hCodeLaw,
    hLeaf,hRel,hEta,hDelta⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
