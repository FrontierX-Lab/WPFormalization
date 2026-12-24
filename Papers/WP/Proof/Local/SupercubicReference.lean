import Papers.WP.Proof.Geometry.ActualOrbitBallArea
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceGauss
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPUnfill
import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledSphereTopology
import Papers.WP.Proof.Geometry.NormalSourceCuspFilling.Compact
/-! Closed hyperbolic reference metric for the original filled surface in genus at least two. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.Joint
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.BorderedSource WP.V5.Local.MarkedReference
open WP.Topology WP.Topology.StandardOrientable WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open Surface.Capping
open WP.V5.GenuineChildCut WP.V5.Local.WPSource
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing
open WP.V5.Spectral.PlanarCutoffs WP.V5.Spectral.ModifiedArea WP.V5.Spectral.SourceCuspFilling

namespace WP.V5.DenseGeometry

/-- Adding the actual cusp centers restores the genus of the native core. -/
theorem filled_model_of_finite_area
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    [CompactSpace (FilledPoint Δ)] (hf : OrbitSurface.area Δ univ ≠ ⊤) :
    Nonempty (FilledPoint Δ ≃ₜ WP.Topology.StandardOrientable.model (geometricGenus Δ hf) 0) := by
  let A := AddedCenters Δ
  let E : OrbitSurface Δ ≃ₜ ↥(Aᶜ) :=
    (oldPoint_isOpenEmbedding Δ).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
      unfold A
      rw [addedCenters_eq_compl_old, compl_compl]))
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  have ha : A.Finite := finite_range _
  have hc : A.ncard = cuspNumber Δ := by
    have hi : Function.Injective (newPoint Δ) := fun _ _ h => Sum.inr.inj h
    exact Set.ncard_range_of_injective hi
  have hu : FiniteBetti (OrbitSurface Δ) := RationalActualCoreEuler.orbit_finite Δ hf
  have hx := (fill_points ha (hu.move E)).2
  have he := geometric_euler Δ hf
  change singularEuler (OrbitSurface Δ) =
    (2 : ℤ) - 2 * (geometricGenus Δ hf : ℤ) - (cuspNumber Δ : ℤ) at he
  rw [← singularEuler_homeomorph E, hc, he] at hx
  obtain ⟨p, ⟨f⟩⟩ := Surface.closed_model (FilledPoint Δ)
  have hp := (singularEuler_homeomorph f).trans (model_singular_euler p 0)
  have heq : p = geometricGenus Δ hf := by omega
  exact heq ▸ Nonempty.intro f

private lemma no_cusp_equiv (Δ : Subgroup SL(2, ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] (h : IsEmpty (ParabolicCuspClass Δ)) :
    Nonempty (OrbitSurface Δ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ) := by
  have hs : Function.Surjective (oldPoint Δ) := by
    rintro (p | c)
    · exact ⟨p, rfl⟩
    · exact isEmptyElim c
  refine ⟨⟨⟨oldPoint Δ, (oldInclusionPartial Δ).symm, oldPartial_symm_oldPoint Δ, ?_⟩,
    oldPoint_analytic Δ, ?_⟩⟩
  · intro q
    obtain ⟨p, rfl⟩ := hs q
    rw [oldPartial_symm_oldPoint]
  · intro q
    obtain ⟨p, rfl⟩ := hs q
    exact unfill_analytic Δ p

/-- Every closed model of genus at least two has a compact reference quotient
in its actual complex structure with area exactly 4π(g-1). -/
theorem closed_hyperbolic_reference
    (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℕ) (hg : 2 ≤ g) (V : M ≃ₜ WP.Topology.StandardOrientable.model g 0) :
    ∃ (Δ : Subgroup SL(2, ℝ)) (_ : DiscreteTopology Δ) (_ : IsCancelSMul Δ ℍ),
      CompactSpace (OrbitSurface Δ) ∧
      Nonempty (M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OrbitSurface Δ) ∧
      OrbitSurface.area Δ univ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
  have hr : WP.Stable g 0 := by unfold Stable; omega
  obtain ⟨r, K, _⟩ := model_uniformization _ (actualWPPants g 0 hr) hr V
    (Fin.elim0 : Fin 0 → M) (fun x => Fin.elim0 x)
  let G := BorderedWP.markedImage r
  let Δ := linearGroup G
  let _ : DiscreteTopology Δ := discreteLinear G
  let _ : IsCancelSMul Δ ℍ := freeLinear G
  let L := classicalLift (Deck G) G.property.2
  let _ : DiscreteTopology L.group := discreteLinear G
  let _ : IsCancelSMul L.group ℍ := freeLinear G
  have hf : OrbitSurface.area Δ univ ≠ ⊤ := finite_area r
  have hn : Nat.card (ParabolicCuspClass Δ) = 0 :=
    actual_cuspClass_card G L (markedImagePeripheral (completeMarking r))
  let _ : Finite (ParabolicCuspClass Δ) := finite_parabolicCuspClass Δ hf
  have h0 : IsEmpty (ParabolicCuspClass Δ) := by
    by_contra! h
    exact Nat.card_pos.ne' hn
  obtain ⟨f⟩ := no_cusp_equiv Δ h0
  let e := K.trans f.symm
  refine ⟨Δ, inferInstance, inferInstance, e.toHomeomorph.compactSpace, ⟨e⟩, ?_⟩
  have ha := image_area r
  rw [image_euler, reference_euler _ (actualWPPants g 0 hr)] at ha
  push_cast at ha
  rw [← ENNReal.ofReal_toReal hf]
  congr 1
  change (OrbitSurface.area Δ univ).toReal / 2 = _ at ha
  linarith

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- Capping all the cusps of the given WP source preserves its prescribed genus. -/
theorem wp_filled_model (W : ClassicalWPSource SB) (g n : ℕ)
    (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    let C := (W.typeData g n hs).sourceCusps X
    letI := C.discrete
    letI := C.free
    Nonempty (FilledPoint C.lift.group ≃ₜ WP.Topology.StandardOrientable.model g 0) := by
  let C := (W.typeData g n hs).sourceCusps X
  let _ := C.discrete
  let _ := C.free
  let _ : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C
  have hf : OrbitSurface.area C.lift.group univ ≠ ⊤ :=
    (source_lift_total_area W hs X).trans_ne ENNReal.ofReal_ne_top
  have h := filled_model_of_finite_area C.lift.group hf
  rwa [wp_lift_geometric_genus W g n hs X hf] at h

/-- A closed reference quotient of the same complex structure as the filled
source on every WP sample. Its area is independent of the number of cusps. -/
theorem wp_closed_hyperbolic_reference (W : ClassicalWPSource SB)
    (g n : ℕ) (hg : 2 ≤ g) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0)) :
    let C := (W.typeData g n hs).sourceCusps X
    letI := C.discrete
    letI := C.free
    ∃ (Δ : Subgroup SL(2, ℝ)) (_ : DiscreteTopology Δ) (_ : IsCancelSMul Δ ℍ),
      CompactSpace (OrbitSurface Δ) ∧
      Nonempty (FilledPoint C.lift.group ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ OrbitSurface Δ) ∧
      OrbitSurface.area Δ univ = ENNReal.ofReal (4 * Real.pi * ((g : ℝ) - 1)) := by
  let C := (W.typeData g n hs).sourceCusps X
  let _ := C.discrete
  let _ := C.free
  let _ : CompactSpace (FilledPoint C.lift.group) := normal_source_filling_compact C
  exact closed_hyperbolic_reference (FilledPoint C.lift.group) g hg
    (wp_filled_model W g n hs X).some

end WP.V5.DenseGeometry

end

/-! Small balls and uniform local covering on closed reference quotients, with no lower
injectivity hypothesis. The packing takes place in the universal cover. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter MeasureTheory
open scoped ENNReal Topology UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel

namespace WP.V5.DenseGeometry

private lemma small_hyperbolic_balls :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℍ, ∀ r : ℝ, 0 < r → r ≤ 5 * R →
      r ^ 2 / 4 ≤ volume.real (ball z r) ∧ volume.real (ball z r) ≤ 16 * r ^ 2 := by
  have hlim : Tendsto (fun t : ℝ => t⁻¹ * Real.sinh t) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
    simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at h
    exact h.mono_left (nhdsGT_le_nhdsNE 0)
  obtain ⟨a, ha, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hlim.eventually_const_lt (by norm_num : (1 : ℝ) / 2 < 1)).and
      (hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2)))
  have ha' : 0 < a := ha
  refine ⟨a / 5, by positivity, ?_⟩
  intro z r hr hr'
  have hp := half_pos hr
  have hh : 1 / 2 < (r / 2)⁻¹ * Real.sinh (r / 2) ∧ (r / 2)⁻¹ * Real.sinh (r / 2) < 2 :=
    h ⟨hp, by linarith⟩
  rw [inv_mul_eq_div, lt_div_iff₀ hp, div_lt_iff₀ hp] at hh
  have he : Real.cosh r - 1 = 2 * Real.sinh (r / 2) ^ 2 := by
    have hc := Real.cosh_two_mul (r / 2)
    rw [show 2 * (r / 2) = r by ring] at hc
    linarith [Real.cosh_sq_sub_sinh_sq (r / 2)]
  rw [Measure.real, WP.Geometry.HyperbolicArea.volume_ball z r hr.le, he,
    ENNReal.toReal_ofReal (by positivity)]
  have hl := pow_le_pow_left₀ (by positivity) hh.1.le 2
  have hu := pow_le_pow_left₀ ((show 0 ≤ 1 / 2 * (r / 2) by positivity).trans hh.1.le) hh.2.le 2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
      (sq_nonneg (Real.sinh (r / 2)))]
  · nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (Real.sinh (r / 2)))]

private lemma cover_upstairs {R : ℝ} (hv : ∀ z : ℍ, ∀ r : ℝ, 0 < r → r ≤ 5 * R →
      r ^ 2 / 4 ≤ volume.real (ball z r) ∧ volume.real (ball z r) ≤ 16 * r ^ 2)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ R) (z : ℍ) :
    ∃ F : Finset ℍ, F.card ≤ 102400 ∧ ball z (3 * r) ⊆ ⋃ y ∈ F, ball y (r / 2) := by
  classical
  obtain ⟨S, hs, hS⟩ := Metric.totallyBounded_iff.mp
    (isCompact_closedBall z (3 * r)).totallyBounded (r / 4) (by positivity)
  let good (F : Finset ℍ) := ∀ x ∈ F, ∀ y ∈ F, x ≠ y → r / 4 ≤ dist x y
  let B := hs.toFinset.filter (fun y => y ∈ ball z (4 * r))
  let A := B.powerset.filter good
  have hA : ∅ ∈ A := by simp [A, good]
  obtain ⟨F, hF, hm⟩ := Finset.exists_max_image A Finset.card ⟨∅, hA⟩
  obtain ⟨hF', hgood⟩ := Finset.mem_filter.mp hF
  have hf := Finset.mem_powerset.mp hF'
  refine ⟨F, ?_, ?_⟩
  · let U := fun y : ℍ => ball y (r / 8)
    have hd : (↑F : Set ℍ).PairwiseDisjoint U := by
      intro i hi j hj hij
      apply Set.disjoint_left.mpr
      intro x hx hy
      have hh := (hgood i hi j hj hij).trans (dist_triangle_left _ _ x)
      linarith [mem_ball.mp hx, mem_ball.mp hy]
    have hsub : (⋃ y ∈ F, U y) ⊆ ball z (5 * r) := by
      refine iUnion_subset fun y => iUnion_subset fun hy x hx => ?_
      have hy' := (Finset.mem_filter.mp (hf hy)).2
      exact mem_ball.mpr ((dist_triangle x y z).trans_lt
        (by linarith [mem_ball.mp hx, mem_ball.mp hy']))
    have hvol := (measureReal_mono (μ := volume) hsub).trans
      (hv z _ (by positivity) (by linarith)).2
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_ball)
      (fun _ _ => measure_ball_lt_top.ne)] at hvol
    have hl := (Finset.sum_le_sum (s := F) (fun i _ =>
      (hv i (r / 8) (by positivity) (by linarith)).1)).trans hvol
    rw [Finset.sum_const, nsmul_eq_mul] at hl
    have hfit : (F.card : ℝ) ≤ 102400 := by
      apply le_of_mul_le_mul_right _ (show 0 < r ^ 2 by positivity)
      linarith
    exact_mod_cast hfit
  intro x hx
  obtain ⟨y, hy'⟩ := mem_iUnion.mp (hS (ball_subset_closedBall hx))
  obtain ⟨hy, hxy⟩ := mem_iUnion.mp hy'
  have hl := mem_ball.mp hxy
  by_contra he
  have h (a : ℍ) (ha : a ∈ F) : r / 2 ≤ dist x a :=
    le_of_not_gt fun ha' => he (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_ball.mpr ha'⟩⟩)
  have hfar (a : ℍ) (ha : a ∈ F) : r / 4 ≤ dist y a := by
    linarith [(h a ha).trans (dist_triangle x y a)]
  have hn : y ∉ F := fun h' => (h y h').not_gt (by linarith)
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨hs.mem_toFinset.mpr hy,
    mem_ball.mpr ((dist_triangle_left y z x).trans_lt (by linarith [mem_ball.mp hx]))⟩
  have hin : insert y F ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset hyB hf), ?_⟩
    intro v hv w hw hvw
    rcases Finset.mem_insert.mp hv with rfl | hv' <;>
      rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact (hvw rfl).elim
    · exact hfar _ hw'
    · rw [dist_comm]; exact hfar _ hv'
    · exact hgood _ hv' _ hw' hvw
  have hh := hm _ hin
  rw [Finset.card_insert_of_notMem hn] at hh
  omega

/-- Local covering number and upper area bound at an absolute positive radius,
including in arbitrarily thin parts of the quotient. -/
theorem reference_ball_bounds :
    ∃ R : ℝ, 0 < R ∧ ∀ (Δ : Subgroup SL(2, ℝ))
      [DiscreteTopology Δ] [IsCancelSMul Δ ℍ],
      ∀ x : OrbitSurface Δ, ∀ r : ℝ, 0 < r → r ≤ R →
      (OrbitSurface.area Δ (ball x (3 * r)) ≤ ENNReal.ofReal (144 * r ^ 2)) ∧
      ∃ F : Finset (OrbitSurface Δ), F.card ≤ 102400 ∧
        ball x (3 * r) ⊆ ⋃ y ∈ F, ball y (r / 2) := by
  classical
  obtain ⟨R, hR, hv⟩ := small_hyperbolic_balls
  refine ⟨R, hR, ?_⟩
  intro Δ _ _ x r hr hr'
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Δ x
  rw [← OrbitSurface.image_ball_projection]
  constructor
  · have h : MeasurableSet (OrbitSurface.projection Δ '' ball z (3 * r)) := by
      rw [OrbitSurface.image_ball_projection]
      exact measurableSet_ball
    rw [OrbitSurface.area_apply Δ h, OrbitSurface.preimage_image_projection, iUnion_inter]
    refine (measure_iUnion_le _).trans ?_
    rw [← (OrbitSurface.isFundamentalDomain Δ).measure_eq_tsum]
    have hh := (hv z (3 * r) (by positivity) (by linarith)).2
    have he := ENNReal.ofReal_le_ofReal (hh.trans_eq (by ring : 16 * (3 * r) ^ 2 = 144 * r ^ 2))
    rwa [ofReal_measureReal measure_ball_lt_top.ne] at he
  obtain ⟨F, hF, hf⟩ := cover_upstairs hv hr hr' z
  refine ⟨F.image (OrbitSurface.projection Δ), Finset.card_image_le.trans hF, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨y, hy'⟩ := mem_iUnion.mp (hf hp)
  obtain ⟨hy, hpy⟩ := mem_iUnion.mp hy'
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨Finset.mem_image_of_mem _ hy,
    mem_ball.mpr ((OrbitSurface.dist_projection_le Δ p y).trans_lt (mem_ball.mp hpy))⟩⟩

end WP.V5.DenseGeometry
end

/-! Select positive mass in finitely many balls whose triple enlargement consumes
only a bounded multiple of the requested mass. The scale changes with the measure. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X]

def patch (F : Finset X) (r : ℝ) : Set X := ⋃ x ∈ F, ball x r

theorem open_patch (F : Finset X) (r : ℝ) : IsOpen (patch F r) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball

private lemma patch_mono {F : Finset X} {r s : ℝ} (h : r ≤ s) :
    patch F r ⊆ patch F s := iUnion₂_mono fun _ _ => ball_subset_ball h

private lemma patch_union {F S T : Finset X} {r : ℝ} (h : ∀ x ∈ F, x ∈ S ∨ x ∈ T) :
    patch F r ⊆ patch S r ∪ patch T r := by
  refine iUnion₂_subset fun x hx => ?_
  rcases h x hx with h | h
  · exact fun p hp => Or.inl (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨h, hp⟩⟩)
  · exact fun p hp => Or.inr (mem_iUnion.mpr ⟨x, mem_iUnion.mpr ⟨h, hp⟩⟩)

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {K : Set X} {R τ : ℝ}

omit [BorelSpace X] in
private lemma batch_bound {m : ℕ} (hτ : 0 < τ)
    (hmax : ∀ T : Finset X, T.card ≤ m → μ.real (patch T R) ≤ τ)
    (n : ℕ) (F : Finset X) (hF : F.card ≤ n * m) :
    μ.real (patch F R) ≤ n * τ := by
  classical
  induction n generalizing F with
  | zero =>
    have hf : F = ∅ := Finset.card_eq_zero.mp (by simpa using hF)
    simp [hf, patch]
  | succ n ih =>
    by_cases h : F.card ≤ m
    · exact (hmax F h).trans (le_mul_of_one_le_left hτ.le (by simp))
    obtain ⟨S, hs, hS⟩ := Finset.exists_subset_card_eq (not_le.mp h).le
    have hl : (F \ S).card ≤ n * m := by
      rw [Finset.card_sdiff_of_subset hs, hS]
      rw [Nat.succ_mul] at hF
      omega
    have h₀ := patch_union (r := R) (F := F) (S := S) (T := F \ S)
      (fun x hx => or_iff_not_imp_left.mpr fun h => Finset.mem_sdiff.mpr ⟨hx, h⟩)
    refine (measureReal_mono h₀).trans ((measureReal_union_le _ _).trans ?_)
    push_cast
    linarith [ih _ hl, hmax S hS.le]

private lemma uniform_light [NullSingletonClass μ] (hK : IsCompact K) (hτ : 0 < τ) :
    ∃ d : ℝ, 0 < d ∧ ∀ x : X, (μ.restrict K).real (ball x d) < τ := by
  have small (x : X) : ∃ r : ℝ, 0 < r ∧ μ.real (ball x r) < τ := by
    have h := tendsto_measure_biInter_gt (μ := μ) (s := ball x) (a := (0 : ℝ))
      (fun _ _ => measurableSet_ball.nullMeasurableSet) (fun _ _ _ => ball_subset_ball)
      ⟨1, zero_lt_one, measure_ne_top _ _⟩
    have he : (⋂ r > 0, ball x r) = {x} := by
      ext y
      simp only [mem_iInter, mem_ball, mem_singleton_iff]
      constructor
      · intro hy
        by_contra hne
        exact (hy _ (dist_pos.mpr hne)).false
      · rintro rfl r hr
        rwa [dist_self]
    rw [he, measure_singleton] at h
    have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
    rw [ENNReal.toReal_zero] at h'
    exact ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
      (h'.eventually_lt_const hτ)).exists
  choose r hr hm using small
  obtain ⟨d, hd, hl⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x => ball x (r x)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x)⟩)
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro x
  rw [measureReal_restrict_apply measurableSet_ball]
  by_cases ha : (ball x (d / 2) ∩ K).Nonempty
  · obtain ⟨y, hy, hyK⟩ := ha
    obtain ⟨z, hz⟩ := hl y hyK
    refine lt_of_le_of_lt (measureReal_mono fun p hp => hz (mem_ball.mpr ?_)) (hm z)
    exact (dist_triangle_right _ _ x).trans_lt (by linarith [mem_ball.mp hp.1, mem_ball.mp hy])
  · rw [Set.not_nonempty_iff_eq_empty.mp ha, measureReal_empty]
    exact hτ

private lemma last_heavy [NullSingletonClass μ] (hK : IsCompact K) (hτ : 0 < τ)
    (hR : 0 < R) (h : ∃ x, τ ≤ (μ.restrict K).real (ball x R)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ (∃ x, τ ≤ (μ.restrict K).real (ball x r)) ∧
      ∀ y, (μ.restrict K).real (ball y (r / 2)) < τ := by
  classical
  obtain ⟨d, hd, hd'⟩ := uniform_light hK hτ (μ := μ)
  let ρ (i : ℕ) := R * (1 / 2 : ℝ) ^ i
  have hp : ∀ i, 0 < ρ i := fun i => by unfold ρ; positivity
  let light (i : ℕ) := ∀ y, (μ.restrict K).real (ball y (ρ i)) < τ
  have hex : ∃ i, light i := by
    have ht : Tendsto ρ atTop (𝓝 0) := by
      simpa only [ρ, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)).const_mul R
    obtain ⟨i, hi⟩ := (ht.eventually_lt_const hd).exists
    exact ⟨i, fun y => lt_of_le_of_lt (measureReal_mono (ball_subset_ball hi.le)) (hd' y)⟩
  have h0 : ¬light 0 := by
    obtain ⟨x, hx⟩ := h
    exact fun hh => hx.not_gt (by simpa [ρ] using hh x)
  have hi : 0 < Nat.find hex := Nat.pos_of_ne_zero fun he => h0 (he ▸ Nat.find_spec hex)
  let k := Nat.find hex - 1
  have hk : k + 1 = Nat.find hex := Nat.sub_add_cancel hi
  have hmax : ¬light k := Nat.find_min hex (by omega)
  unfold light at hmax
  push Not at hmax
  refine ⟨ρ k, hp _, mul_le_of_le_one_right hR.le
    (pow_le_one₀ (by norm_num) (by norm_num)), hmax, ?_⟩
  rw [show ρ k / 2 = ρ (Nat.find hex) by
    rw [← hk]; unfold ρ; rw [pow_succ]; ring]
  exact Nat.find_spec hex

/-- The same local covering estimate works at every stage, after restricting
the sampling measure to the part not yet used. -/
theorem select_patch [NullSingletonClass μ] (hK : IsCompact K) (hτ : 0 < τ)
    (hμ : τ ≤ μ.real K) (hR : 0 < R)
    (hcov : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ F : Finset X, F.card ≤ 102400 ∧ ball x (3 * r) ⊆ patch F (r / 2)) :
    ∃ (r : ℝ) (F : Finset X), 0 < r ∧ r ≤ R ∧ F.Nonempty ∧ (F.card = 1 ∨ r = R) ∧
      τ ≤ μ.real (patch F r ∩ K) ∧ μ.real (patch F (3 * r) ∩ K) ≤ 204800 * τ := by
  classical
  let ν := μ.restrict K
  by_cases h : ∃ x, τ ≤ ν.real (ball x R)
  · obtain ⟨r, hr, hr', ⟨x, hx⟩, hl⟩ := last_heavy hK hτ hR h
    obtain ⟨A, hA, ha⟩ := hcov x r hr hr'
    refine ⟨r, {x}, hr, hr', Finset.singleton_nonempty _, Or.inl (Finset.card_singleton _), ?_, ?_⟩
    · rw [← measureReal_restrict_apply (open_patch _ _).measurableSet]
      simpa [ν, patch] using hx
    · rw [← measureReal_restrict_apply (open_patch _ _).measurableSet]
      simp only [patch, Finset.mem_singleton, iUnion_iUnion_eq_left]
      refine (measureReal_mono ha).trans ((measureReal_biUnion_finset_le A _).trans ?_)
      apply (Finset.sum_le_card_nsmul _ _ _ (fun y _ => (hl y).le)).trans
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast hA.trans (by decide : 102400 ≤ 204800)) hτ.le
  push Not at h
  let M := {m : ℕ | ∃ F : Finset X, F.card = m ∧ τ ≤ ν.real (patch F R)}
  have hM : M.Nonempty := by
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover (fun x => ball x R) (fun _ => isOpen_ball)
      (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self hR⟩)
    refine ⟨_, F, rfl, ?_⟩
    unfold ν
    have hsub : K ⊆ patch F R := hF
    rwa [measureReal_restrict_apply (open_patch _ _).measurableSet,
      inter_eq_self_of_subset_right hsub]
  obtain ⟨F, hF, hf⟩ := Nat.sInf_mem hM
  have hpos : F.Nonempty := by
    by_contra! hn
    simp [hn, patch, hτ.not_ge] at hf
  have htwo : 2 ≤ F.card := by
    by_contra hh
    have h₁ := Finset.card_pos.mpr hpos
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (show F.card = 1 by omega)
    exact (h x).not_ge (by simpa [patch] using hf)
  refine ⟨R, F, hR, le_rfl, hpos, Or.inr rfl, ?_, ?_⟩
  · rwa [← measureReal_restrict_apply (open_patch _ _).measurableSet]
  rw [← measureReal_restrict_apply (open_patch _ _).measurableSet]
  have hmax : ∀ T : Finset X, T.card ≤ F.card - 1 → ν.real (patch T R) ≤ τ := by
    intro T hT
    by_contra! h'
    have hmin := Nat.sInf_le (show T.card ∈ M from ⟨T, rfl, h'.le⟩)
    omega
  choose A hA ha using fun x => hcov x R hR le_rfl
  let S := F.biUnion A
  have hS : S.card ≤ 204800 * (F.card - 1) := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _
      (fun x _ => hA x)).trans ?_)
    rw [smul_eq_mul]
    omega
  have hs : patch F (3 * R) ⊆ patch S R := by
    refine iUnion₂_subset fun x hx => (ha x).trans ((patch_mono (half_lt_self hR).le).trans ?_)
    exact iUnion₂_subset fun y hy =>
      fun p hp => mem_iUnion.mpr ⟨y, mem_iUnion.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hp⟩⟩
  exact (measureReal_mono hs).trans (by simpa using batch_bound hτ hmax _ _ hS)

end WP.V5.DenseGeometry.Capacitors

end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X]

/-- A measurable local bound records one Lipschitz constant for each point,
valid on a neighborhood of that point. -/
def Controls (b f : X → ℝ) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ b x * dist y z

variable [MeasurableSpace X] [BorelSpace X] {μ ν : Measure X}
  {K : Set X} {R τ : ℝ}

/-- A trial function on the reference metric with explicit cost. -/
structure Trial (ν : Measure X) (E : ℝ) (f b : X → ℝ) : Prop where
  cont : Continuous f
  supp : HasCompactSupport f
  range : ∀ p, f p ∈ Icc (0 : ℝ) 1
  meas : Measurable b
  nn : ∀ p, 0 ≤ b p
  ctrl : Controls b f
  cost : (∫⁻ x, ENNReal.ofReal ((b x)^2) ∂ν) ≤ ENNReal.ofReal E

private def budget (ν : Measure X) (R : ℝ) : ℝ := 144 + ν.real univ / R^2

omit [MeasurableSpace X] [BorelSpace X] in
private theorem patch_iff {F : Finset X} {r : ℝ} {x : X} (h : F.Nonempty) :
    x ∈ patch F r ↔ infDist x (F : Set X) < r := by
  simp [patch, infDist_lt_iff (Finset.coe_nonempty.mpr h)]

variable [ProperSpace X] [IsFiniteMeasure ν]

private lemma raw_trial {F : Finset X} {r : ℝ} (hF : F.Nonempty)
    (hr : 0 < r) (hr' : r ≤ R) (hchoice : F.card = 1 ∨ r = R)
    (hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
      ν (ball x (3 * r)) ≤ ENNReal.ofReal (144 * r ^ 2)) :
    ∃ f b : X → ℝ, Trial ν (budget ν R) f b ∧
      (∀ x ∈ patch F r, f x = 1) ∧ (∀ x ∉ patch F (3 * r), f x = 0) := by
  classical
  let d := fun x => infDist x (F : Set X)
  have hd : Continuous d := continuous_infDist_pt _
  let f := fun x => max 0 (min 1 (2 - d x / r))
  let S := patch F (3 * r)
  let b := S.indicator (fun _ => 1 / r)
  have hs : MeasurableSet S := (open_patch _ _).measurableSet
  have hzero (x : X) (hx : 2 * r ≤ d x) : f x = 0 :=
    max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ((le_div_iff₀ hr).mpr hx)))
  have hout (x : X) (hx : x ∉ S) : 2 * r < d x :=
    lt_of_lt_of_le (by linarith : 2 * r < 3 * r) (not_lt.mp (mt (patch_iff hF).mpr hx))
  refine ⟨f, b, ⟨?_, ?_, ?_, measurable_const.indicator hs, ?_, ?_, ?_⟩, ?_,
    fun x hx => hzero x (hout x hx).le⟩
  · exact continuous_const.max (continuous_const.min
      (continuous_const.sub (hd.div_const _)))
  · apply HasCompactSupport.intro (F.isCompact_biUnion
      (fun x _ => isCompact_closedBall x (3 * r)))
    intro x hx
    apply hzero x
    refine (hout x (fun h => hx ?_)).le
    exact (iUnion₂_mono (fun _ _ => ball_subset_closedBall)) h
  · exact fun x => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro x
    by_cases hx : x ∈ S <;> simp [b, hx, hr.le]
  · intro x
    by_cases hx : x ∈ S
    · refine ⟨univ, isOpen_univ, trivial, ?_⟩
      intro y _ z _
      have hnn := mul_nonneg (one_div_nonneg.mpr hr.le) (dist_nonneg (x := y) (y := z))
      rw [show b x = 1 / r from indicator_of_mem hx _]
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using hnn) ?_)
      refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using hnn) ?_)
      rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr, div_mul_eq_mul_div,
        one_mul]
      apply div_le_div_of_nonneg_right _ hr.le
      have hl := (lipschitz_infDist_pt (F : Set X)).dist_le_mul z y
      simpa [Real.dist_eq, d, dist_comm z y] using hl
    · refine ⟨{y | 2 * r < d y}, isOpen_lt continuous_const hd, hout x hx, ?_⟩
      intro y hy z hz
      rw [hzero y (le_of_lt hy), hzero z (le_of_lt hz),
        show b x = 0 from indicator_of_notMem hx _]
      simp
  · have he : (fun x => ENNReal.ofReal ((b x)^2)) =
        S.indicator (fun _ => ENNReal.ofReal ((1/r)^2)) := by
      ext1 x
      by_cases hx : x ∈ S <;> simp [b, hx]
    rw [he, lintegral_indicator hs, setLIntegral_const,
      ← ofReal_measureReal (μ := ν) (s := S),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow, one_pow, one_div, inv_mul_eq_div]
    unfold budget
    rcases hchoice with h | rfl
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h
      have hv : ν.real S ≤ 144 * r^2 := by
        have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol x r hr hr')
        rw [ENNReal.toReal_ofReal (by positivity)] at h
        simpa [S, patch, Measure.real] using h
      exact ((div_le_iff₀ (by positivity : 0 < r ^ 2)).mpr hv).trans
        (le_add_of_nonneg_right (div_nonneg measureReal_nonneg (sq_nonneg _)))
    · exact (div_le_div_of_nonneg_right (measureReal_mono (subset_univ S)) (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by norm_num))
  · intro x hx
    have h : d x / r < 1 := (div_lt_one hr).mpr ((patch_iff hF).mp hx)
    unfold f
    rw [min_eq_left (by linarith : 1 ≤ 2 - d x / r), max_eq_right zero_le_one]

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} {K : Set X} {R τ : ℝ}

private def Plateaus (μ : Measure X) (K : Set X) (τ : ℝ) (f : ℕ → X → ℝ) (i : ℕ) :=
  ∃ P : Set X, MeasurableSet P ∧ P ⊆ K ∧ τ ≤ μ.real P ∧
    ∀ x ∈ P, f i x = 1 ∧ ∀ j < i, f j x = 0

private theorem choose_raw [ProperSpace X] [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hK : IsCompact K) (hτ : 0 < τ) (hR : 0 < R)
    (hb : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
      ν (ball x (3 * r)) ≤ ENNReal.ofReal (144 * r ^ 2) ∧
      ∃ F : Finset X, F.card ≤ 102400 ∧ ball x (3 * r) ⊆ patch F (r / 2))
    (n : ℕ) (hn : n * (204800 * τ) ≤ μ.real K) :
    ∃ f b : ℕ → X → ℝ, ∀ i < n,
      Trial ν (budget ν R) (f i) (b i) ∧ Plateaus μ K τ f i := by
  induction n generalizing K with
  | zero => exact ⟨0, 0, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n ih =>
    push_cast at hn
    have h0 : τ ≤ μ.real K := by nlinarith [show 0 ≤ (n : ℝ) * τ by positivity]
    obtain ⟨r, F, hr, hr', hF, hcase, hm, he⟩ :=
      select_patch hK hτ h0 hR (fun x r h h' => (hb x r h h').2)
    obtain ⟨g, a, hg, hone, hzero⟩ :=
      raw_trial hF hr hr' hcase (fun x r h h' => (hb x r h h').1)
    let S := patch F (3 * r)
    have ho : IsOpen S := open_patch _ _
    have hk : IsCompact (K \ S) := hK.diff ho
    have hl : n * (204800 * τ) ≤ μ.real (K \ S) := by
      rw [show K \ S = K \ (S ∩ K) by ext x; simp,
        measureReal_sdiff inter_subset_right (ho.measurableSet.inter hK.measurableSet)]
      unfold S
      linarith
    obtain ⟨f, b, hf⟩ := ih hk hl
    refine ⟨(Nat.casesOn · g f), (Nat.casesOn · a b), ?_⟩
    rintro (_ | i) hi
    · refine ⟨hg, patch F r ∩ K, (open_patch _ _).measurableSet.inter hK.measurableSet,
        inter_subset_right, hm, fun x hx => ⟨hone x hx.1, ?_⟩⟩
      exact fun j hj => (Nat.not_lt_zero j hj).elim
    obtain ⟨ht, P, hP, hs, hm, hp⟩ := hf i (Nat.lt_of_succ_lt_succ hi)
    refine ⟨ht, P, hP, hs.trans sdiff_subset, hm, fun x hx => ⟨(hp x hx).1, ?_⟩⟩
    rintro (_ | j) hj
    · exact hzero x (hs hx).2
    exact (hp x hx).2 j (Nat.lt_of_succ_lt_succ hj)

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X] (f : ℕ → X → ℝ)

/-- The maximum of the earlier cutoffs, with zero as the initial value. -/
private def prior : ℕ → X → ℝ
  | 0 => 0
  | n + 1 => fun x => max (prior n x) (f n x)

private def clipped (i : ℕ) (x : X) : ℝ :=
  max 0 (min (3 * f i x - 2) (1 - 3 * prior f i x))

omit [MetricSpace X] in
private theorem prior_zero {i : ℕ} {x : X} (h : ∀ j < i, f j x = 0) :
    prior f i x = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [prior, h i (by omega), ih fun j hj => h j (by omega), max_self]

omit [MetricSpace X] in
private theorem prior_ge {i j : ℕ} (h : j < i) (x : X) : f j x ≤ prior f i x := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [prior]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hh | rfl
    · exact le_max_of_le_left (ih hh)
    exact le_max_right _ _

private theorem prior_cont {i : ℕ} (hc : ∀ j < i, Continuous (f j)) :
    Continuous (prior f i) := by
  induction i with
  | zero => exact continuous_const
  | succ i ih =>
    rw [prior]
    exact (ih fun j hj => hc j (by omega)).max (hc i (by omega))

omit [MetricSpace X] in
private theorem prior_est {i : ℕ} {y z : X} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j < i, |f j y - f j z| ≤ L) : |prior f i y - prior f i z| ≤ L := by
  induction i with
  | zero => simpa [prior] using hL
  | succ i ih =>
    rw [prior]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      (ih fun j hj => h j (by omega)) (h i (by omega)))

omit [MetricSpace X] in
private theorem clipped_est {i : ℕ} {y z : X} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ j ≤ i, |f j y - f j z| ≤ L) :
    |clipped f i y - clipped f i z| ≤ 3 * L := by
  unfold clipped
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by rw [sub_self, abs_zero]; positivity) ?_)
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (h i le_rfl) (by norm_num)
  · rw [sub_sub_sub_cancel_left, abs_sub_comm, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    exact mul_le_mul_of_nonneg_left (prior_est f hL (fun j hj => h j hj.le)) (by norm_num)

private theorem clipped_support {i : ℕ} (hc : ∀ j ≤ i, Continuous (f j)) :
    tsupport (clipped f i) ⊆ {x | 2 ≤ 3 * f i x ∧ 3 * prior f i x ≤ 1} := by
  apply closure_minimal
  · intro x hx
    change clipped f i x ≠ 0 at hx
    constructor
    · by_contra! h
      exact hx (max_eq_left ((min_le_left _ _).trans (sub_nonpos.mpr h.le)))
    · by_contra! h
      exact hx (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h.le)))
  rw [ofPred_and]
  exact (isClosed_le continuous_const (continuous_const.mul (hc i le_rfl))).inter
    (isClosed_le (continuous_const.mul (prior_cont f fun j hj => hc j hj.le)) continuous_const)

private theorem clipped_disjoint {n : ℕ} (hc : ∀ j < n, Continuous (f j))
    {i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    Disjoint (tsupport (clipped f i)) (tsupport (clipped f j)) := by
  suffices ∀ i j : ℕ, i < j → j < n →
      Disjoint (tsupport (clipped f i)) (tsupport (clipped f j)) by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this i j h hj
    exact (this j i h hi).symm
  intro a b ha hb
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  have h₁ := (clipped_support f (i := a) (fun j hj => hc j (by omega)) hx).1
  have h₂ := (clipped_support f (i := b) (fun j hj => hc j (by omega)) hy).2
  linarith [prior_ge f ha x]

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X] {f b : ℕ → X → ℝ} {n : ℕ}

private def joint (b : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  3 * Real.sqrt (∑ i ∈ Finset.range n, (b i x)^2)

private def charge (f b : ℕ → X → ℝ) (n i : ℕ) : X → ℝ :=
  (tsupport (clipped f i)).indicator (joint b n)

private theorem charge_ctrl (h : ∀ j < n, Controls (b j) (f j)) {i : ℕ} (hi : i < n) :
    Controls (charge f b n i) (clipped f i) := by
  classical
  intro x
  by_cases hx : x ∈ tsupport (clipped f i)
  · choose U ho hx' hl using fun j hj => h j hj x
    let V := ⋂ j : Fin n, U j j.isLt
    refine ⟨V, isOpen_iInter_of_finite (fun j => ho j j.isLt),
      mem_iInter.mpr (fun j => hx' j j.isLt), ?_⟩
    intro y hy z hz
    rw [show charge f b n i x = joint b n x from indicator_of_mem hx _, joint, mul_assoc]
    refine clipped_est f (mul_nonneg (Real.sqrt_nonneg _) dist_nonneg) ?_
    intro j hj
    have hj' := lt_of_le_of_lt hj hi
    refine (hl j hj' y (mem_iInter.mp hy ⟨j, hj'⟩) z (mem_iInter.mp hz ⟨j, hj'⟩)).trans ?_
    apply mul_le_mul_of_nonneg_right _ dist_nonneg
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
      (f := fun j => (b j x)^2) (fun j _ => sq_nonneg _) (Finset.mem_range.mpr hj'))
  · refine ⟨(tsupport (clipped f i))ᶜ, (isClosed_tsupport _).isOpen_compl, hx, ?_⟩
    have hz (z : X) (hz : z ∉ tsupport (clipped f i)) : clipped f i z = 0 :=
      by_contra fun hn => hz (subset_closure hn)
    intro y hy z hz'
    rw [hz y hy, hz z hz', show charge f b n i x = 0 from indicator_of_notMem hx _]
    simp

variable [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {E : ℝ}

private theorem charge_meas (h : ∀ j < n, Measurable (b j)) (i : ℕ) :
    Measurable (charge f b n i) := by
  have hsum := Finset.measurable_sum (Finset.range n)
    (f := fun j x => (b j x)^2) (fun j hj => (h j (Finset.mem_range.mp hj)).pow_const 2)
  exact (measurable_const.mul hsum.sqrt).indicator (isClosed_tsupport _).measurableSet

omit [MeasurableSpace X] [BorelSpace X] in
private theorem charge_nn (i : ℕ) (x : X) : 0 ≤ charge f b n i x := by
  unfold charge
  apply indicator_nonneg
  intro y _
  unfold joint
  positivity

omit [MeasurableSpace X] [BorelSpace X] in
private theorem charge_pointwise (h : ∀ j < n, Continuous (f j)) (b : ℕ → X → ℝ) (x : X) :
    (∑ i ∈ Finset.range n, ENNReal.ofReal ((charge f b n i x)^2)) ≤
      9 * ∑ j ∈ Finset.range n, ENNReal.ofReal ((b j x)^2) := by
  classical
  by_cases hx : ∃ i < n, x ∈ tsupport (clipped f i)
  · obtain ⟨i, hi, hx⟩ := hx
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi) ?_]
    · rw [charge, indicator_of_mem hx, joint, mul_pow, Real.sq_sqrt
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)), ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      norm_num
    intro j hj hne
    have hy := Set.disjoint_left.mp
      (clipped_disjoint f h hi (Finset.mem_range.mp hj) hne.symm) hx
    rw [charge, indicator_of_notMem hy]
    simp
  · push Not at hx
    rw [Finset.sum_eq_zero fun j hj => ?_]
    · exact bot_le
    rw [charge, indicator_of_notMem (hx j (Finset.mem_range.mp hj))]
    simp

private theorem charge_total (h : ∀ j < n, Trial ν E (f j) (b j)) :
    (∑ i ∈ Finset.range n, ∫⁻ x, ENNReal.ofReal ((charge f b n i x)^2) ∂ν) ≤
      9 * (n * ENNReal.ofReal E) := by
  have hc (j : ℕ) (hj : j < n) := (h j hj).cont
  have hm (j : ℕ) (hj : j < n) := (h j hj).meas
  have hs (j : ℕ) (hj : j ∈ Finset.range n) :
      Measurable (fun x => ENNReal.ofReal ((b j x)^2)) :=
    ((hm j (Finset.mem_range.mp hj)).pow_const 2).ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun j _ =>
    ((charge_meas (f := f) hm j).pow_const 2).ennreal_ofReal)]
  refine (lintegral_mono (μ := ν) (charge_pointwise hc b)).trans ?_
  rw [lintegral_const_mul _ (Finset.measurable_sum _ hs), lintegral_finsetSum _ hs]
  apply mul_le_mul' le_rfl
  apply (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal E)
    (fun j hj => (h j (Finset.mem_range.mp hj)).cost)).trans
  rw [Finset.card_range, nsmul_eq_mul]

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

private theorem low_cost {k : ℕ} {E : ℝ} (hE : 0 < E) (a : ℕ → ℝ≥0∞)
    (h : (∑ i ∈ Finset.range (2 * k), a i) ≤ 9 * ((2 * k : ℕ) * ENNReal.ofReal E)) :
    ∃ e : Fin k ↪ ℕ, ∀ i, e i < 2 * k ∧ a (e i) ≤ ENNReal.ofReal (18 * E) := by
  classical
  let s := Finset.range (2 * k)
  let L := ENNReal.ofReal (18 * E)
  let A := s.filter fun i => L < a i
  have heq : 9 * ((2 * k : ℕ) * ENNReal.ofReal E) = k * L := by
    unfold L
    rw [ENNReal.ofReal_mul (by norm_num)]
    norm_num
    ring
  have ha : A.card ≤ k := by
    have h1 : (A.card : ℝ≥0∞) * L ≤ (k : ℝ≥0∞) * L := by
      calc
        _ = ∑ _i ∈ A, L := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ A, a i := Finset.sum_le_sum fun i hi =>
            (show L < a i from (Finset.mem_filter.mp hi).2).le
        _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => bot_le)
        _ ≤ _ := h.trans_eq heq
    have hL : L ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < 18 * E)).ne'
    exact_mod_cast (ENNReal.mul_le_mul_iff_left hL ENNReal.ofReal_ne_top).mp h1
  have hk : k ≤ (s \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _)]
    unfold s
    rw [Finset.card_range]
    change k ≤ 2 * k - A.card
    omega
  obtain ⟨F, hF, hf⟩ := Finset.exists_subset_card_eq hk
  let e := (Finset.equivFinOfCardEq hf).symm
  refine ⟨⟨(fun i => (e i).val), fun i j h => e.injective (Subtype.ext h)⟩, ?_⟩
  intro i
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp (hF (e i).property)
  exact ⟨Finset.mem_range.mp hi, not_lt.mp fun hl => hn (Finset.mem_filter.mpr ⟨hi, hl⟩)⟩

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace WP.V5.DenseGeometry.Capacitors

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} {K : Set X} {R τ : ℝ}

/-- For every positive integer k, the same constants suffice for k disjoint
capacitors. The sampling and energy measures are independent. -/
theorem disjoint_trials [ProperSpace X] [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] [NullSingletonClass μ] (hK : IsCompact K)
    (hm : 0 < μ.real K) (hR : 0 < R)
    (hb : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ R →
      ν (ball x (3 * r)) ≤ ENNReal.ofReal (144 * r ^ 2) ∧
      ∃ F : Finset X, F.card ≤ 102400 ∧ ball x (3 * r) ⊆ patch F (r / 2))
    (k : ℕ) (hk : 0 < k) :
    ∃ f b : Fin k → X → ℝ,
      Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) ∧
      ∀ i, Trial ν (18 * (144 + ν.real univ / R^2)) (f i) (b i) ∧
        ∃ P : Set X, MeasurableSet P ∧ P ⊆ K ∧
          μ.real K / (409600 * k) ≤ μ.real P ∧ ∀ x ∈ P, f i x = 1 := by
  let τ := μ.real K / (409600 * k)
  have hτ : 0 < τ := by unfold τ; positivity
  have hvol : ((2 * k : ℕ) : ℝ) * (204800 * τ) ≤ μ.real K := by
    unfold τ
    push_cast
    exact le_of_eq (by field_simp; ring)
  obtain ⟨f, b, h⟩ := choose_raw hK hτ hR hb _ hvol
  have ht (i : ℕ) (hi : i < 2 * k) := (h i hi).1
  have hc (i : ℕ) (hi : i < 2 * k) := (ht i hi).cont
  let a (i : ℕ) := ∫⁻ x, ENNReal.ofReal ((charge f b (2 * k) i x)^2) ∂ν
  have hE : 0 < budget ν R :=
    add_pos_of_pos_of_nonneg (by norm_num) (div_nonneg measureReal_nonneg (sq_nonneg _))
  obtain ⟨e, he⟩ := low_cost hE a (charge_total ht)
  refine ⟨clipped f ∘ e, charge f b (2 * k) ∘ e,
    fun i j hij => clipped_disjoint f hc (he i).1 (he j).1 (e.injective.ne hij), ?_⟩
  intro i
  obtain ⟨hi, ha⟩ := he i
  have hprev := prior_cont f (i := e i) fun j hj => hc j (hj.trans hi)
  have hself := ht (e i) hi
  refine ⟨⟨?_, ?_, ?_, charge_meas (fun j hj => (ht j hj).meas) _,
    charge_nn _, charge_ctrl (fun j hj => (ht j hj).ctrl) hi, ha⟩, ?_⟩
  · exact continuous_const.max
      (((continuous_const.mul hself.cont).sub continuous_const).min
        (continuous_const.sub (continuous_const.mul hprev)))
  · refine hself.supp.mono ?_
    intro x hx
    have h1 := (clipped_support f (i := e i) (fun j hj => hc j (hj.trans_lt hi))
      (subset_closure hx)).1
    exact fun heq => by change f (e i) x = 0 at heq; linarith
  · intro x
    refine ⟨le_max_left _ _, max_le zero_le_one ((min_le_left _ _).trans ?_)⟩
    linarith [(hself.range x).2]
  · obtain ⟨P, hP, hs, hm, hp⟩ := (h (e i) hi).2
    refine ⟨P, hP, hs, hm, ?_⟩
    intro x hx
    change clipped f (e i) x = 1
    rw [clipped, (hp x hx).1, prior_zero f (hp x hx).2]
    norm_num

end WP.V5.DenseGeometry.Capacitors
end
