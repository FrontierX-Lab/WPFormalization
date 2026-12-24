import Papers.WP.Proof.Local.SupercubicEnergy
import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorSpan
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeFinitePunctureGenusBound
/-! The finite-puncture negative form bound with a single positive constant, for
all stable types and all positive potentials on the original WP source. -/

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

open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral
open WP.V5.Spectral.OriginalRayleigh WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped InnerProductSpace

/-- Three auxiliary points give one reference construction in all genera.
They are unrelated to the original marked points. -/
theorem auxiliary_reference
    (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (g : ℕ) (V : M ≃ₜ WP.Topology.StandardOrientable.model g 0) :
    ∃ (Δ : Subgroup SL(2, ℝ)) (_ : DiscreteTopology Δ) (_ : IsCancelSMul Δ ℍ),
      Nonempty (M ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ) ∧
      OrbitSurface.area Δ univ = ENNReal.ofReal (2 * Real.pi * (2 * (g : ℝ) + 1)) := by
  let x : M := Classical.arbitrary _
  let c := chartAt ℂ x
  have hi := infinite_of_mem_nhds (c x) (c.open_target.mem_nhds (mem_chart_target ℂ x))
  let _ : Infinite c.target := hi.to_subtype
  let m : Fin 3 ↪ ↥c.target := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let b : Fin 3 → M := fun i => c.symm (m i)
  have hb : Function.Injective b :=
    fun i j h => m.injective (Subtype.ext (c.symm.injOn (m i).2 (m j).2 h))
  have hr : WP.Stable g 3 := by unfold Stable; omega
  obtain ⟨r, K, _⟩ := model_uniformization _ (actualWPPants g 3 hr) hr V b hb
  let G := BorderedWP.markedImage r
  let Δ := linearGroup G
  let _ : DiscreteTopology Δ := discreteLinear G
  let _ : IsCancelSMul Δ ℍ := freeLinear G
  have hf : OrbitSurface.area Δ univ ≠ ⊤ := finite_area r
  refine ⟨Δ, inferInstance, inferInstance, ⟨K⟩, ?_⟩
  have ha := image_area r
  rw [image_euler, reference_euler _ (actualWPPants g 3 hr)] at ha
  push_cast at ha
  rw [← ENNReal.ofReal_toReal hf]
  congr 1
  change (OrbitSurface.area Δ univ).toReal / 2 = _ at ha
  linarith

private theorem constant_trial (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ∃ V : Submodule ℂ (ActualPDE.L2Space Γ), FiniteDimensional ℂ V ∧
      Module.finrank ℂ V = 1 ∧ ∀ u ∈ V, ActualDualEnergy.energy Γ hG u = 0 := by
  let V := Submodule.span ℂ {ActualOperator.oneL2 Γ}
  refine ⟨V, inferInstance, finrank_span_singleton (source_oneL2_ne_zero Γ), ?_⟩
  have hv : V ≤ PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) 0 :=
    Submodule.span_le.mpr (singleton_subset_iff.mpr (source_oneL2_mem_eigenspace_zero Γ hG))
  intro u hu
  obtain ⟨hd, he⟩ := (mem_eigenspace_iff _ _ _).mp (hv hu)
  have h := source_energy_eq_domain_inner Γ hG ⟨u, hd⟩
  rw [he] at h
  simpa using h

private theorem area_atomless (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] : NullSingletonClass (OrbitSurface.area Γ) := by
  constructor
  intro x
  obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ x
  rw [← image_singleton, OrbitSurface.area_image Γ (measurableSet_singleton _)
    (Set.injOn_singleton _ _), UpperHalfPlane.volume_eq_lintegral, image_singleton]
  simp

end WP.V5.DenseGeometry
end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups ENNReal
open WP WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling
open WP.V5.Spectral.PlanarCutoffs WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral

namespace WP.V5.DenseGeometry.Capacitors

variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (e : FilledPoint Γ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ FilledPoint Δ)

private theorem overlap_conull [IsFiniteMeasure (OrbitSurface.area Δ)] :
    OrbitSurface.area Γ (overlap e)ᶜ = 0 := by
  let _ := area_atomless Γ
  let _ : Finite (ParabolicCuspClass Δ) :=
    finite_parabolicCuspClass Δ (measure_ne_top _ _)
  have hc : (range (oldPoint Δ))ᶜ ⊆ range (newPoint Δ) := by
    rintro (q | c) h
    · exact (h ⟨q, rfl⟩).elim
    · exact ⟨c, rfl⟩
  have hi := (e.injective.comp (oldPoint_isOpenEmbedding Γ).injective)
  exact ((finite_range _).subset hc |>.preimage hi.injOn).measure_zero _

private theorem sampling [IsFiniteMeasure (OrbitSurface.area Γ)]
    [IsFiniteMeasure (OrbitSurface.area Δ)] :
    ∃ μ : Measure (OrbitSurface Δ), IsFiniteMeasure μ ∧ NullSingletonClass μ ∧
      μ.real univ = (OrbitSurface.area Γ).real univ ∧
      ∀ P : Set (OrbitSurface Δ), MeasurableSet P →
        ∃ S : Set (OrbitSurface Γ), MeasurableSet S ∧
          μ.real P = (OrbitSurface.area Γ).real S ∧
          ∀ x ∈ S, x ∈ overlap e ∧ restrictOld Γ Δ e x ∈ P := by
  classical
  let p := OrbitSurface.projection Δ UpperHalfPlane.I
  let F := (overlap e).piecewise (restrictOld Γ Δ e) (fun _ => p)
  have hA := (overlap_open e).measurableSet
  have hcont : ContinuousOn (restrictOld Γ Δ e) (overlap e) :=
    fun _ h => (match_analytic e h).continuousAt.continuousWithinAt
  have hF : Measurable F := hcont.measurable_piecewise continuousOn_const hA
  let μ := (OrbitSurface.area Γ).map F
  have he (P : Set (OrbitSurface Δ)) (hP : MeasurableSet P) :
      μ P = OrbitSurface.area Γ (F ⁻¹' P ∩ overlap e) := by
    rw [measure_inter_conull (overlap_conull e)]
    exact Measure.map_apply hF hP
  have hf (x : OrbitSurface Γ) (hx : x ∈ overlap e) : F x = restrictOld Γ Δ e x :=
    piecewise_eq_of_mem _ _ _ hx
  refine ⟨μ, inferInstance, ?_, ?_, ?_⟩
  · let _ := area_atomless Γ
    constructor
    intro q
    rw [he _ (measurableSet_singleton q)]
    apply Set.Subsingleton.measure_zero
    intro x hx y hy
    apply match_injective e hx.2 hy.2
    rw [← hf x hx.2, ← hf y hy.2]
    exact (show F x = q from hx.1).trans (show F y = q from hy.1).symm
  · simp only [measureReal_def, μ, Measure.map_apply hF MeasurableSet.univ, preimage_univ]
  · intro P hP
    refine ⟨_, (hF hP).inter hA, congrArg ENNReal.toReal (he P hP), ?_⟩
    intro x hx
    exact ⟨hx.2, hf x hx.2 ▸ (show F x ∈ P from hx.1)⟩

private theorem mass_norm {u : OrbitSurface Γ → ℂ}
    (hu : MemLp u 2 (OrbitSurface.area Γ)) {S : Set (OrbitSurface Γ)}
    (hs : MeasurableSet S) (hone : ∀ x ∈ S, u x = 1)
    [IsFiniteMeasure (OrbitSurface.area Γ)] :
    (OrbitSurface.area Γ).real S ≤ ‖hu.toLp u‖ ^ 2 := by
  let μ := OrbitSurface.area Γ
  have hi : Integrable (fun q => ‖u q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hn : ‖hu.toLp u‖ ^ 2 = ∫ q, ‖u q‖ ^ 2 ∂μ := by
    have hN : 0 ≤ ∫ q, ‖u q‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    rw [Lp.norm_toLp, hu.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, show (2 : ℝ)⁻¹ = 1/2 by norm_num]
    rw [← Real.sqrt_eq_rpow, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hN]
  rw [hn]
  calc
    _ = ∫ q, S.indicator (fun _ => (1 : ℝ)) q ∂μ := by
        rw [integral_indicator hs]
        simp [μ]
    _ ≤ _ := by
        apply integral_mono ((integrable_const (1 : ℝ)).indicator hs) hi
        intro q
        dsimp only
        by_cases hq : q ∈ S
        · rw [indicator_of_mem hq, hone q hq, norm_one, one_pow]
        · rw [indicator_of_notMem hq]
          exact sq_nonneg _

private theorem reference_trials [IsFiniteMeasure (OrbitSurface.area Γ)]
    [IsFiniteMeasure (OrbitSurface.area Δ)]
    {R : ℝ} (hR : 0 < R)
    (hb : ∀ x : OrbitSurface Δ, ∀ r : ℝ, 0 < r → r ≤ R →
      OrbitSurface.area Δ (Metric.ball x (3 * r)) ≤ ENNReal.ofReal (144 * r ^ 2) ∧
      ∃ F : Finset (OrbitSurface Δ), F.card ≤ 102400 ∧
        Metric.ball x (3 * r) ⊆ patch F (r / 2))
    (k : ℕ) (hk : 0 < k) :
    ∃ f b : Fin k → OrbitSurface Δ → ℝ,
      Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))) ∧
      ∀ i, Trial (OrbitSurface.area Δ)
          (18 * (144 + (OrbitSurface.area Δ).real univ / R^2)) (f i) (b i) ∧
        ∃ S : Set (OrbitSurface Γ), MeasurableSet S ∧
          (OrbitSurface.area Γ).real univ / (819200 * k) ≤ (OrbitSurface.area Γ).real S ∧
          ∀ x ∈ S, pull e (f i) x = 1 := by
  obtain ⟨μ, hμ, ha, he, hs⟩ := sampling e
  have hm : 0 < μ.real univ := by
    rw [he, measureReal_def]
    exact ENNReal.toReal_pos (CompleteFiniteType.actual_area_positive Γ).ne' (measure_ne_top _ _)
  have hh := half_pos hm
  have hlt : ENNReal.ofReal (μ.real univ / 2) < μ univ :=
    (ENNReal.ofReal_lt_iff_lt_toReal hh.le (measure_ne_top _ _)).mpr (half_lt_self hm)
  obtain ⟨K, _, hK, hmass⟩ := MeasurableSet.univ.exists_lt_isCompact_of_ne_top
    (measure_ne_top _ _) hlt
  have hmass' : μ.real univ / 2 < μ.real K :=
    (ENNReal.ofReal_lt_iff_lt_toReal hh.le (measure_ne_top _ _)).mp hmass
  obtain ⟨f, b, hd, h⟩ := disjoint_trials hK (hh.trans hmass') hR hb k hk
  refine ⟨f, b, hd, ?_⟩
  intro i
  obtain ⟨ht, P, hp, _, hv, hone⟩ := h i
  obtain ⟨S, hS, heq, hw⟩ := hs P hp
  refine ⟨ht, S, hS, ?_, ?_⟩
  · rw [← heq, ← he]
    refine le_trans ?_ hv
    rw [show μ.real univ / (819200 * k) = (μ.real univ / 2) / (409600 * k) by
      ring]
    exact div_le_div_of_nonneg_right hmass'.le (by positivity)
  intro x hx
  rw [pull, indicator_of_mem (hw x hx).1]
  exact hone _ (hw x hx).2

private theorem trial_span [IsFiniteMeasure (OrbitSurface.area Γ)]
    {E t : ℝ} {k : ℕ} (hk : 0 < k)
    {f b : Fin k → OrbitSurface Δ → ℝ}
    (hd : Pairwise (fun i j => Disjoint (tsupport (f i)) (tsupport (f j))))
    (h : ∀ i, Trial (OrbitSurface.area Δ) E (f i) (b i) ∧
        ∃ S : Set (OrbitSurface Γ), MeasurableSet S ∧
          (OrbitSurface.area Γ).real univ / (819200 * k) ≤ (OrbitSurface.area Γ).real S ∧
          ∀ x ∈ S, pull e (f i) x = 1)
    (ht : 0 < t)
    (he : 8 * E ≤ t * ((OrbitSurface.area Γ).real univ / (819200 * k))) :
    ∃ (u : Fin k → ActualPDE.Surface Γ → ℂ) (hu : ∀ i, MemLp (u i) 2 (ActualPDE.surfaceArea Γ))
      (gx gy : Fin k → Plane → ℂ),
      (∀ i, (hu i).toLp (u i) ≠ 0) ∧
      Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))) ∧
      (∀ i, IsWeakGradient Γ (u i) (gx i) (gy i)) ∧
      ∀ i, gradientEnergy Γ (gx i) (gy i) ≤ ENNReal.ofReal (t * ‖(hu i).toLp (u i)‖^2) := by
  classical
  let u (i : Fin k) (q : OrbitSurface Γ) : ℂ := pull e (f i) q
  have hu (i) : MemLp (u i) 2 (OrbitSurface.area Γ) := by
    have hc : Continuous (u i) := Complex.continuous_ofReal.comp
      (pull_continuous e (h i).1.supp (h i).1.cont)
    refine MemLp.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
    rw [show u i q = (pull e (f i) q : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs, pull]
    by_cases hq : q ∈ overlap e
    · rw [indicator_of_mem hq, Function.comp_apply, abs_of_nonneg ((h i).1.range _).1]
      exact ((h i).1.range _).2
    rw [indicator_of_notMem hq, abs_zero]
    exact zero_le_one
  have hm (i) : (OrbitSurface.area Γ).real univ / (819200 * k) ≤
      ‖(hu i).toLp (u i)‖^2 := by
    obtain ⟨S, hs, hM, h1⟩ := (h i).2
    exact hM.trans (mass_norm (hu i) hs fun x hx => by simp only [u, h1 x hx, Complex.ofReal_one])
  let a (i) := originalRealLift Γ (pull e (f i))
  refine ⟨u, hu, fun i p => ((lineDeriv ℝ (a i) p (1, 0) : ℝ) : ℂ),
    fun i p => ((lineDeriv ℝ (a i) p (0, 1) : ℝ) : ℂ), ?_, ?_,
    fun i => pull_weak_gradient e (h i).1, ?_⟩
  · intro i hz
    have hpos : 0 < (OrbitSurface.area Γ).real univ :=
      ENNReal.toReal_pos (CompleteFiniteType.actual_area_positive Γ).ne' (measure_ne_top _ _)
    have h1 := hm i
    rw [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h1
    exact (not_lt.mpr h1) (by positivity)
  · have hs (i) : tsupport (u i) ⊆ (e ∘ oldPoint Γ) ⁻¹' (oldPoint Δ '' tsupport (f i)) := by
      refine (closure_mono ?_).trans (pull_support e (h i).1.supp)
      intro x hx h0
      exact hx (by change pull e (f i) x = 0 at h0; simp only [u, h0, Complex.ofReal_zero])
    intro i j hij
    apply Set.disjoint_left.mpr
    intro p hp hq
    obtain ⟨x, hx, he⟩ := hs i hp
    obtain ⟨y, hy, he'⟩ := hs j hq
    exact Set.disjoint_left.mp (hd hij) hx
      ((oldPoint_isOpenEmbedding Δ).injective (he'.trans he.symm) ▸ hy)
  · intro i
    exact (pull_gradient_cost e (h i).1).trans (ENNReal.ofReal_le_ofReal
      (he.trans (mul_le_mul_of_nonneg_left (hm i) ht.le)))

private def energyFactor (R : ℝ) := 144 * (144 + 4 * Real.pi / R^2)

private def countFactor (R : ℝ) := 1 / (4 * 819200 * energyFactor R)

private theorem factor_pos (R : ℝ) : 0 < energyFactor R := by
  unfold energyFactor
  positivity

private theorem trial_arithmetic (R A t : ℝ) (g : ℕ)
    (hm : 1 < countFactor R * t * A / ((g : ℝ) + 1)) :
    ∃ k : ℕ, 0 < k ∧ countFactor R * t * A / ((g : ℝ) + 1) ≤ k ∧
      8 * (18 * (144 + 2 * Real.pi * (2 * (g : ℝ) + 1) / R^2)) ≤
        (t / 2) * (A / (819200 * k)) := by
  let m := countFactor R * t * A / ((g : ℝ) + 1)
  change 1 < m at hm
  let k := ⌊2 * m⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr (by linarith)
  have hlo : m ≤ (k : ℝ) := by
    have h : 2 * m < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hhi : (k : ℝ) ≤ 2 * m := Nat.floor_le (by linarith)
  have hC := factor_pos R
  have hg : 0 < (g : ℝ) + 1 := by positivity
  refine ⟨k, hk, hlo, ?_⟩
  calc
    _ ≤ energyFactor R * ((g : ℝ) + 1) := by
      have hl : 2 * Real.pi * (2 * (g : ℝ) + 1) ≤
          4 * Real.pi * ((g : ℝ) + 1) := by linarith [Real.pi_pos]
      have h := div_le_div_of_nonneg_right hl (sq_nonneg R)
      unfold energyFactor
      rw [mul_div_right_comm (4 * Real.pi)] at h
      linarith [show 0 ≤ (g : ℝ) by positivity]
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (by positivity : 0 < 819200 * (k : ℝ))).mpr
      calc
        _ = (energyFactor R * ((g : ℝ) + 1) * 819200) * k := by ring
        _ ≤ (energyFactor R * ((g : ℝ) + 1) * 819200) * (2 * m) :=
          mul_le_mul_of_nonneg_left hhi (by positivity)
        _ = _ := by unfold m countFactor; field_simp; ring

/-- Uniform count bound before passing to positive energies. -/
theorem negative_subspaces :
    ∃ c : ℝ, 0 < c ∧ ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
      [IsCancelSMul Γ ℍ] [IsFiniteMeasure (ActualPDE.surfaceArea Γ)] [CompactSpace (FilledPoint Γ)]
      (g : ℕ), Nonempty (FilledPoint Γ ≃ₜ WP.Topology.StandardOrientable.model g 0) →
      ∀ (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
      (t : ℝ), 0 < t →
      ∃ V : Submodule ℂ (ActualPDE.L2Space Γ), FiniteDimensional ℂ V ∧
        c * t * (ActualPDE.surfaceArea Γ univ).toReal / ((g : ℝ) + 1) ≤
          (Module.finrank ℂ V : ℝ) ∧
        ∀ u ∈ V, u ≠ 0 →
          ActualDualEnergy.energy Γ hG u < ENNReal.ofReal (t * ‖u‖^2) := by
  obtain ⟨R, hR, hb⟩ := reference_ball_bounds
  refine ⟨countFactor R, by unfold countFactor; have := factor_pos R; positivity, ?_⟩
  intro Γ _ _ hμ _ g hmodel hG t ht
  let A := (OrbitSurface.area Γ).real univ
  let _ : IsFiniteMeasure (OrbitSurface.area Γ) := hμ
  by_cases hlo : countFactor R * t * A / ((g : ℝ) + 1) ≤ 1
  · obtain ⟨V, hV, hd, hz⟩ := constant_trial Γ hG
    refine ⟨V, hV, ?_, ?_⟩
    · rw [hd, Nat.cast_one]
      exact hlo
    intro u hu hne
    rw [hz u hu]
    exact ENNReal.ofReal_pos.mpr (mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hne)))
  obtain ⟨k, hk, hd, he⟩ := trial_arithmetic R A t g (not_le.mp hlo)
  obtain ⟨Δ, hΔ, hfree, ⟨e⟩, harea⟩ :=
    auxiliary_reference (FilledPoint Γ) g hmodel.some
  let _ : IsFiniteMeasure (OrbitSurface.area Δ) :=
    ⟨harea.trans_lt ENNReal.ofReal_lt_top⟩
  obtain ⟨f, b, hdisj, htrial⟩ := reference_trials e hR (hb Δ) k hk
  have hv : (OrbitSurface.area Δ).real univ = 2 * Real.pi * (2 * (g : ℝ) + 1) := by
    rw [measureReal_def, harea, ENNReal.toReal_ofReal (by positivity)]
  rw [← hv] at he
  obtain ⟨u, hu, gx, gy, hnz, hd', hgrad, he'⟩ :=
    trial_span e hk hdisj htrial (half_pos ht) he
  obtain ⟨V, hV, hdim, hform⟩ := original_form_subspace_of_disjoint_gradients
    Γ hG u hu hnz hd' gx gy hgrad _ (half_pos ht).le he'
  refine ⟨V, hV, ?_, ?_⟩
  · rw [hdim]
    exact hd
  intro w hw hne
  have hw' := sq_pos_of_pos (norm_pos_iff.mpr hne)
  exact (hform w hw).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (mul_pos ht hw')).mpr
    (mul_lt_mul_of_pos_right (half_lt_self ht) hw'))

end WP.V5.DenseGeometry.Capacitors
end

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology
open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
namespace WP.V5.DenseGeometry
universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)

/-- The original finite-puncture input, proved for the literal WP source. -/
theorem finite_puncture_negative_form : FinitePunctureNegativeFormBound W hG := by
  obtain ⟨c, hc, h⟩ := Capacitors.negative_subspaces
  refine ⟨c, hc, ?_⟩
  intro g n hs X t ht
  let Γ := (sourceLift W g n hs X).group
  let _ : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let _ : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := sourceLift_finiteArea W g n hs X
  let _ : CompactSpace (FilledPoint Γ) :=
    normal_source_filling_compact ((W.typeData g n hs).sourceCusps X)
  exact h Γ g (wp_filled_model W g n hs X) (hG g n hs X) t ht

end WP.V5.DenseGeometry
end

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP WP.External WP.Probability WP.V5.AmbientSpectral
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.Stage1.SupercriticalActualRates
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint WP.V5.Task2.CriticalMoving.Wrappers
open scoped ENNReal NNReal _root_.Topology
namespace WP.V5.DenseGeometry

universe u v w
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
  (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

/-- Uniform count of actual positive energies after removing the constant mode. -/
theorem source_positive_count_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : Stable g n) (_hn : 0 < n)
      (X : G.Moduli g n (fun _ => 0)) (t : ℝ), 0 < t → t < 1 / 4 → ∀ j : ℕ,
      ((j + 1 : ℕ) : ℝ) ≤ c * t *
        (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) / ((g : ℝ) + 1) →
      (j : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val ≤ t} :=
  source_positive_count_from_finite_puncture_genus W hG (finite_puncture_negative_form W hG)


private theorem count_of_positive_ranks {m : ℝ} {N : ℝ≥0∞}
    (h : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) ≤ m → (j : ℝ≥0∞) ≤ N) :
    ENNReal.ofReal (m / 2) ≤ 1 + N := by
  by_cases hm : m ≤ 1
  · exact (ENNReal.ofReal_le_ofReal (by linarith : m / 2 ≤ 1)).trans
      (by rw [ENNReal.ofReal_one]; exact le_add_right le_rfl)
  have hp : 0 < ⌊m⌋₊ := Nat.floor_pos.mpr (not_le.mp hm).le
  let j := ⌊m⌋₊ - 1
  have hj : j + 1 = ⌊m⌋₊ := Nat.sub_add_cancel hp
  have hh := h j (by rw [hj]; exact Nat.floor_le (by linarith))
  have hlo : m / 2 ≤ ((j + 1 : ℕ) : ℝ) := by
    rw [hj]
    have hpos : 1 ≤ (⌊m⌋₊ : ℝ) := by exact_mod_cast hp
    linarith [Nat.lt_floor_add_one m]
  apply (ENNReal.ofReal_le_ofReal hlo).trans
  rw [ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one, add_comm]
  exact add_le_add_right hh _

/-- Strict lower count including the constant. The reference measure
counts positive levels with multiplicity and gives zero weight to zero. -/
theorem source_strict_count_including_zero :
    ∃ c : ℝ, 0 < c ∧ ∀ (g n : ℕ) (hs : Stable g n) (_hn : 0 < n)
      (X : G.Moduli g n (fun _ => 0)) (t : ℝ), 0 < t → t < 1 / 4 →
      ENNReal.ofReal (c * t * (2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))) / ((g : ℝ) + 1)) ≤
      1 + ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
        (hG g n hs X) {e | e.val < t} := by
  obtain ⟨c, hc, h⟩ := source_positive_count_uniform W hG
  refine ⟨c / 4, by positivity, ?_⟩
  intro g n hs hn X t ht ht'
  let A := 2 * Real.pi * (2 * (g : ℝ) - 2 + (n : ℝ))
  change ENNReal.ofReal (c / 4 * t * A / ((g : ℝ) + 1)) ≤ _
  rw [show c / 4 * t * A / ((g : ℝ) + 1) =
    (c * (t / 2) * A / ((g : ℝ) + 1)) / 2 by ring]
  apply count_of_positive_ranks
  intro j hj
  exact (h g n hs hn X (t / 2) (half_pos ht) ((half_lt_self ht).trans ht') j hj).trans
    (measure_mono fun x hx => lt_of_le_of_lt hx (half_lt_self ht))

/-- The fourth-root prefix estimate for the genuine native spectral point. -/
theorem native_fourth_root_count
    (n : ℕ → ℕ) (hn : DenseGrowth n) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
      (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0
        (nnrealPrefixWindow (Real.toNNReal (C * Real.sqrt
          (Real.sqrt ((g : ℝ) ^ 3 / (n g : ℝ)))))) :=
  source_native_finite_puncture_microscopic_fourth_root_count W hG S R
    (finite_puncture_negative_form W hG) n hn j

/-- Every fixed positive scaled threshold contains arbitrarily many positive ranks. -/
theorem native_supercubic_collapse
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop atTop)
    (j : ℕ) (M : ℝ≥0) (hM : 0 < M) :
    ∀ᶠ g in atTop, ∀ X : G.Moduli g (n g) (fun _ => 0), j ≤
      (nativeSourceSpectrumPointAg W hG S R g (n g) X).count ℝ≥0 (nnrealPrefixWindow M) :=
  source_native_supercubic_scaled_levels_collapse W hG S R
    (finite_puncture_negative_form W hG) n hn hSuper j M hM

/-- The native spectral laws escape every compact set in the vague topology. -/
theorem native_supercubic_escape
    (n : ℕ → ℕ) (hn : DenseGrowth n)
    (hSuper : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop atTop)
    (K : Set (PointMeasure ℝ≥0)) (hK : IsCompact K) :
    ∀ᶠ g in atTop, wpProbability G g (n g)
      {X | nativeSourceSpectrumPointAg W hG S R g (n g) X ∈ K} = 0 :=
  source_native_supercubic_no_compact_spectral_mass W hG S R
    (finite_puncture_negative_form W hG) n hn hSuper K hK

end WP.V5.DenseGeometry
end
