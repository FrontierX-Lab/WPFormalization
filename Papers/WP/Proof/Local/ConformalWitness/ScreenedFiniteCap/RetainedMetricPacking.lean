import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedWaistLift
import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.NativeMetric
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Geometry.PoincareBallArea

/-! A physical separation estimate at the retained points and an area
budget for their actual nearby balls bound the retained diameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Stage1
open WP.External.HyperbolicPacking

/-- The physical quotient ball at a point with the specified deck
displacement gap is an embedded hyperbolic disk of its actual radius. -/
theorem native_ball_area_at_displacement_gap (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (x : ℍ) (r : ℝ) (hr : 0 ≤ r)
    (hGap : ∀ g ∈ Γ.val.group, g ≠ 1 → 2*r ≤ dist x (g • x)) :
    let := nativeMetric Γ
    area Γ (ball (projection Γ x) r) = ENNReal.ofReal (diskArea r) := by
  let := nativeMetric Γ
  have hBall : projection Γ '' ball x r = ball (projection Γ x) r := by
    ext p
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (orbit_le_dist Γ y x).trans_lt hy
    · intro hp
      obtain ⟨y,rfl⟩ := projection_surjective Γ p
      obtain ⟨g,hg⟩ := orbit_minimum Γ x y
      have hnear : (g : PSL2) • y ∈ ball x r := by
        change dist (g • y) x < r
        rw [dist_comm, ← hg,orbit_comm]
        exact hp
      exact ⟨g • y,hnear,projection_smul Γ g y⟩
  have hInj : InjOn (projection Γ) (ball x r) := by
    intro u hu v hv he
    obtain ⟨g,hg⟩ := (projection_eq_iff Γ u v).mp he
    by_cases hg1 : g = 1
    · simpa only [hg1,one_smul] using hg
    have hg1' : (g : PSL2) ≠ 1 := fun h => hg1 (Subtype.ext h)
    have h := dist_triangle x (g • u) (g • x)
    rw [(deck_isometry Γ g).dist_eq, hg, dist_comm x v] at h
    exact ((not_lt_of_ge (hGap g.val g.property hg1'))
      (h.trans_lt (by change dist v x < r at hv; change dist u x < r at hu; linarith))).elim
  change area Γ (ball (projection Γ x) r) = _
  rw [← hBall, NativeQuotient.area_image Γ l measurableSet_ball hInj,
    WP.Geometry.HyperbolicArea.volume_ball x r hr]
  rfl

private theorem dist_le_of_preconnected_ball_packing {X : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (E U : Set X) (hE : IsPreconnected E)
    (r : ℝ) (hr : 0 < r) (M : ℕ) (v : ℝ≥0∞)
    (hMass : μ U < ((M+1 : ℕ) : ℝ≥0∞)*v)
    (hB : ∀ x ∈ E, ball x r ⊆ U ∧ v ≤ μ (ball x r))
    (x y : X) (hx : x ∈ E) (hy : y ∈ E) :
    dist x y ≤ 2*r*(M : ℝ) := by
  by_contra! hfar
  have hPts (i : Fin (M+1)) : ∃ p ∈ E, dist x p = 2*r*(i.val : ℝ) := by
    have hi : (i.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show i.val ≤ M by omega)
    have hnon : 0 ≤ 2*r*(i.val : ℝ) := by positivity
    have hupper : 2*r*(i.val : ℝ) ≤ dist x y :=
      (mul_le_mul_of_nonneg_left hi (by positivity)).trans hfar.le
    have hMem : 2*r*(i.val : ℝ) ∈ Icc (dist x x) (dist x y) := by
      rw [dist_self]
      exact ⟨hnon,hupper⟩
    exact hE.intermediate_value hx hy (continuous_const.dist continuous_id).continuousOn hMem
  choose f hf hDist using hPts
  have hSep (i j : Fin (M+1)) (hij : (i.val : ℕ) < j.val) :
      2*r ≤ dist (f i) (f j) := by
    have hIJ : (i.val : ℝ)+1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hDiff := mul_le_mul_of_nonneg_left hIJ (show 0 ≤ 2*r by positivity)
    have hT := dist_triangle x (f i) (f j)
    rw [hDist,hDist] at hT
    linarith
  have hDis : Pairwise (fun i j : Fin (M+1) => Disjoint (ball (f i) r) (ball (f j) r)) := by
    intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    have hD : 2*r ≤ dist (f i) (f j) := by
      rcases lt_or_gt_of_ne hne with h | h
      · exact hSep i j h
      · rw [dist_comm]
        exact hSep j i h
    apply Set.disjoint_left.mpr
    intro p hp hq
    have hT := dist_triangle (f i) p (f j)
    change dist p (f i) < r at hp
    change dist p (f j) < r at hq
    rw [dist_comm (f i) p] at hT
    linarith
  have hU : (⋃ i, ball (f i) r) ⊆ U := iUnion_subset (fun i => (hB (f i) (hf i)).1)
  have hArea : ((M+1 : ℕ) : ℝ≥0∞)*v ≤ μ (⋃ i, ball (f i) r) := by
    rw [measure_iUnion hDis (fun _ => measurableSet_ball),tsum_fintype]
    calc
      _ = ∑ _ : Fin (M+1), v := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => (hB (f i) (hf i)).2
  exact (not_lt_of_ge (hArea.trans (measure_mono hU))) hMass

/-- The bounded-area physical ball packing yields the precise diameter
estimate for the retained lift of the same waist. Its area hypothesis is
only for the original r-neighborhood of the retained quotient. -/
theorem waist_retained_diameter_of_displacement_gap (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) (lH : SL2Lift (Deck (waistSideGroup p)))
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (t r : ℝ) (ht : 0 ≤ t) (hr : 0 < r) (M : ℕ)
    (hDepth : ¬ waistSideDeepCusp p t)
    (hGap : ∀ z ∈ waistRetainedLift p t, ∀ g ∈ (waistSideGroup p).val.group,
      g ≠ 1 → 2*r ≤ dist z (g • z))
    (hMass : let H := waistSideGroup p
      let := nativeMetric H
      area H (⋃ z ∈ waistRetainedLift p t, ball (projection H z) r) <
        ((M+1 : ℕ) : ℝ≥0∞)*ENNReal.ofReal (diskArea r)) :
    ∀ z ∈ waistRetainedLift p t,
      quotientDistance (waistSideGroup p) (projection (waistSideGroup p) z)
        (projection (waistSideGroup p) p.val.2) ≤ 2*r*(M : ℝ) := by
  let H := waistSideGroup p
  let := nativeMetric H
  let B := waistRetainedLift p t
  let E := projection H '' B
  let U := ⋃ z ∈ B, ball (projection H z) r
  have hE : IsPreconnected E :=
    (waistRetainedLift_preconnected p l hSimple t ht).image _
      (continuous_projection H).continuousOn
  have hU : ∀ x ∈ E, ball x r ⊆ U ∧ ENNReal.ofReal (diskArea r) ≤ area H (ball x r) := by
    rintro _ ⟨z,hz,rfl⟩
    refine ⟨fun q hq => mem_iUnion₂.mpr ⟨z,hz,hq⟩,?_⟩
    rw [native_ball_area_at_displacement_gap H lH z r hr.le (hGap z hz)]
  intro z hz
  have hroot := (waistRetainedLift_root_orbit p l t hDepth).1
  exact dist_le_of_preconnected_ball_packing (area H) E U hE r hr M
    (ENNReal.ofReal (diskArea r)) hMass hU (projection H z) (projection H p.val.2)
    (mem_image_of_mem _ hz) (mem_image_of_mem _ hroot)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
