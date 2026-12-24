import Papers.WP.Proof.Spectral.Cheeger.DenseSignedCutDistance
import Papers.WP.Proof.Geometry.ActualCutTrimmedMass.ActualTrimmedPrimitiveCollars
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! A geodesic cut on the original complete quotient supplies a BV competitor
of relaxed perimeter at most the sum of its original geodesic periods. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.DenseCheeger

open Set Filter Metric MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups _root_.Topology
open WP.Analysis.MetricRelaxation WP.Analysis.RelaxedCheeger
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut Axial Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicCollar
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem area_primitive_metric_band (c : Classes.Primitive Γ)
    (hs : InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c))) (R : ℝ)
    (hR : R ≤ Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2))) :
    OrbitSurface.area Γ {p | infDist p (Classes.trace Γ c) < R} =
      ENNReal.ofReal (2 * Classes.length Γ c * Real.sinh R) := by
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  have hdeck : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hγ := representedAxis_hyperbolic Γ u γ hdeck
  have hper := representedAxis_period_eq Γ u γ hdeck
  have htrace := representedAxis_projected_trace_eq Γ u γ hγ hdeck
  change R ≤ Real.arsinh (1 / Real.sinh (u.period / 2)) at hR
  change OrbitSurface.area Γ {p | infDist p (OrbitSurface.projection Γ '' range u.axis) < R} =
    ENNReal.ofReal (2 * u.period * Real.sinh R)
  rw [htrace, hper]
  exact actual_simple_subcollar_area Γ (FreeLoops.primitiveLoop Γ u)
    (primitiveLoop_simple_of_period_inj Γ u hs) (FreeLoops.primitiveLift Γ u) (fun _ => rfl)
    γ (FreeLoops.primitiveLift_endpoints Γ u) hγ R (hper ▸ hR)

/-- The relaxed perimeter of an original open geodesic cut side is at most
its geodesic length even when that side contains an entire cusp. -/
theorem geodesic_cut_relaxed_perimeter_le [IsFiniteMeasure (OrbitSurface.area Γ)]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D) (hDne : D.Nonempty) (hDc : Dᶜ.Nonempty)
    (hfront : frontier D ⊆ cutTrace Γ F) :
    perimeter (OrbitSurface.area Γ) D hD.measurableSet (measure_ne_top _ _) ≤
      ENNReal.ofReal (∑ c ∈ F, Classes.length Γ c) := by
  let μ := OrbitSurface.area Γ
  let f := signedCutDistance D
  have hf := signedCutDistance_lipschitz D
  have hsign : {x | 0 < f x} = D := Set.ext (signedCutDistance_pos_iff hD hDc)
  have hzero : {x | f x = 0} = frontier D :=
    Set.ext (signedCutDistance_eq_zero_iff hD hDne hDc)
  have hz : μ {x | f x = 0} = 0 := by
    rw [hzero]
    exact measure_mono_null hfront (MarkedCut.cutTrace_area_zero Γ F)
  have hslope : ∀ᵐ x ∂μ, localSlope f x ≤ 1 := by
    have hh : μ (frontier D) = 0 := by rwa [hzero] at hz
    exact (measure_eq_zero_iff_ae_notMem.mp hh).mono fun _ hx => localSlope_signedCutDistance_le hD hx
  let : PathConnectedSpace (OrbitSurface Γ) :=
    (OrbitSurface.projection_surjective Γ).pathConnectedSpace (OrbitSurface.continuous_projection Γ)
  have hfrontne : (frontier D).Nonempty := nonempty_frontier_iff.mpr
    ⟨hDne, fun h => by simp [h] at hDc⟩
  let ε (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hε n : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [one_div, ε] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let R (n : ℕ) := ε n + ε n ^ 2
  have hR n : ε n < R n := by dsimp [R]; nlinarith [sq_pos_of_pos (hε n)]
  have hRlim : Tendsto R atTop (𝓝 0) := by simpa [R] using hεlim.add (hεlim.pow 2)
  let L := ∑ c ∈ F, Classes.length Γ c
  let B (n : ℕ) := ENNReal.ofReal (L * (Real.sinh (R n) / R n) * (1 + ε n))
  have hsinh : Tendsto (fun n => Real.sinh (R n) / R n) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one
      (Eventually.of_forall fun n => ((hε n).trans (hR n)).ne')).mp
      (Real.isEquivalent_sinh.comp_tendsto hRlim)
  have hB : Tendsto B atTop (𝓝 (ENNReal.ofReal L)) := by
    have h1 : Tendsto (fun n => 1 + ε n) atTop (𝓝 (1 : ℝ)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hεlim
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := L)).mul hsinh |>.mul h1)
    simpa [B, Function.comp_def] using h
  have hwidth c : 0 < Real.arsinh (1 / Real.sinh (Classes.length Γ c / 2)) :=
    Real.arsinh_pos_iff.mpr (one_div_pos.mpr (Real.sinh_pos_iff.mpr (by
      linarith [Classes.length_pos Γ c])))
  have hEventually : ∀ᶠ n in atTop, ∀ c : F,
      R n < Real.arsinh (1 / Real.sinh (Classes.length Γ c.val / 2)) :=
    eventually_all.mpr fun c => hRlim.eventually_lt_const (hwidth c.val)
  have hband : ∀ᶠ n in atTop, ENNReal.ofReal (2 * ε n)⁻¹ * μ {x | |f x| ≤ ε n} ≤ B n := by
    filter_upwards [hEventually] with n hn
    let tube (c : F) : Set (OrbitSurface Γ) := {p | infDist p (Classes.trace Γ c.val) < R n}
    have hsub : {x | |f x| ≤ ε n} ⊆ ⋃ c : F, tube c := by
      intro x hx
      have hdist := infDist_frontier_le_abs_signedCutDistance (orbitSurface_ball_isPreconnected Γ)
        hD hDne hDc x
      obtain ⟨p, hp, hdistp⟩ := isClosed_frontier.exists_infDist_eq_dist hfrontne x
      obtain ⟨c, hc, hpc⟩ := hfront hp
      refine mem_iUnion.mpr ⟨⟨c, hc⟩, ?_⟩
      change infDist x (Classes.trace Γ c) < R n
      exact ((infDist_le_dist_of_mem hpc).trans (hdistp.symm.trans_le
        (hdist.trans hx))).trans_lt (hR n)
    have hArea : μ {x | |f x| ≤ ε n} ≤ ENNReal.ofReal (2 * L * Real.sinh (R n)) := by
      calc
        _ ≤ μ (⋃ c : F, tube c) := measure_mono hsub
        _ ≤ ∑ c : F, μ (tube c) := measure_iUnion_fintype_le _ _
        _ = _ := by
          have he (c : F) : μ (tube c) = ENNReal.ofReal (2 * Classes.length Γ c.val * Real.sinh (R n)) :=
            area_primitive_metric_band Γ c.val (hs c.val c.property) _ (hn c).le
          simp_rw [he]
          rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (fun (c : F) _ => mul_nonneg
            (mul_nonneg two_pos.le (Classes.length_pos Γ c.val).le)
            (Real.sinh_nonneg_iff.mpr ((hε n).trans (hR n)).le))]
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_coe_sort F (Classes.length Γ)]
    refine (mul_le_mul_of_nonneg_left hArea bot_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hR' : R n ≠ 0 := ((hε n).trans (hR n)).ne'
    have hε' : ε n ≠ 0 := (hε n).ne'
    change (2 * ε n)⁻¹ * (2 * L * Real.sinh (R n)) =
      L * (Real.sinh (R n) / R n) * (1 + ε n)
    field_simp [hR', hε']
    dsimp only [R]
    ring
  have hp := perimeter_le_of_signed_band μ (OrbitSurface.projection Γ UpperHalfPlane.I)
    f hf hslope hz ε hε hεlim B (ENNReal.ofReal L) hband hB
  simpa only [hsign] using hp

/-- The actual BV Cheeger constant is bounded by the geodesic ratio of
each positive-area smaller side of any genuine geodesic cut. -/
theorem actualBVcheeger_le_geodesic_cut_ratio [IsFiniteMeasure (OrbitSurface.area Γ)]
    (F : Finset (Classes.Primitive Γ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (D : Set (OrbitSurface Γ)) (hD : IsOpen D) (hDne : D.Nonempty) (hDc : Dᶜ.Nonempty)
    (hfront : frontier D ⊆ cutTrace Γ F) (hpos : 0 < OrbitSurface.area Γ D)
    (hsmall : OrbitSurface.area Γ D ≤ OrbitSurface.area Γ univ / 2) :
    WP.V5.Task2.CriticalMoving.Cheeger.actualBVCheeger Γ ≤
      ENNReal.ofReal (∑ c ∈ F, Classes.length Γ c) / OrbitSurface.area Γ D := by
  let μ := OrbitSurface.area Γ
  have hp := geodesic_cut_relaxed_perimeter_le Γ F hs D hD hDne hDc hfront
  let D' : AdmissibleSet μ := ⟨D, hD.measurableSet, hpos, hsmall, hp.trans_lt ENNReal.ofReal_lt_top⟩
  exact (iInf_le (fun s : AdmissibleSet μ => perimeter μ s.val s.property.choose
    (measure_ne_top μ s.val) / μ s.val) D').trans (ENNReal.div_le_div_right hp (μ D))

end WP.Spectral.DenseCheeger
