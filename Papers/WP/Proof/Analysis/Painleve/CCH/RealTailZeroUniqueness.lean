import Papers.WP.Proof.Analysis.Painleve.CCH.RealTailGreenEquation
import Papers.WP.Proof.Analysis.Painleve.CCH.StableGreenZeroUniqueness

/-! Zero stable amplitude implies actual real-tail two-jet equality, for a
usual linear ODE with an integrable perturbation and ordinary bounded jets. -/
noncomputable section
namespace WP.Analysis.RealTailStable
open MeasureTheory Set Filter StableGreen
open scoped Topology BoundedContinuousFunction
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

/-- No NativeSmall, background function, exponential bound or Green identity
is assumed. The latter inputs are proved from these ordinary real ODE data. -/
theorem real_tail_zero_unique (q p v : ℝ → ℂ) (T : ℝ)
    (hv : ContinuousOn v (Ici T)) (hvi : IntegrableOn v (Ici T))
    (hq : ∀ t : ℝ, T ≤ t → HasDerivAt q (p t) t)
    (hp : ∀ t : ℝ, T ≤ t → HasDerivAt p (q t + v t * q t) t)
    (hb : ∃ C : ℝ, ∀ t : ℝ, T ≤ t → ‖q t‖ ≤ C ∧ ‖p t‖ ≤ C)
    (hzero : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * q t) atTop (𝓝 0)) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → q t = 0 ∧ p t = 0 := by
  obtain ⟨C,hb⟩ := hb
  have hl : Tendsto (fun R : ℝ => ∫ t : ℝ in Ici R, ‖v t‖) atTop (𝓝 0) :=
    tendsto_integral_Ici_zero (μ := volume) tendsto_id
  obtain ⟨S,hS⟩ := eventually_atTop.mp
    (hl.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let R := max T (max S 2)
  have hTR : T ≤ R := le_max_left _ _
  have hSR : S ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h2R : 2 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hqc : ContinuousOn q (Ici R) := fun t ht =>
    (hq t (hTR.trans ht)).continuousAt.continuousWithinAt
  have hvr := hv.mono (Ici_subset_Ici.mpr hTR)
  have hir := hvi.mono_set (Ici_subset_Ici.mpr hTR)
  let u : Tail R →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => q t) (continuousOn_iff_continuous_domRestrict.mp hqc)
    C (fun t => (hb t (hTR.trans t.property)).1)
  have hgreen := real_tail_green_equation q p v (by linarith : 0 ≤ R) hvr hir
    (fun t ht => hq t (hTR.trans ht)) (fun t ht => hp t (hTR.trans ht))
    (fun t ht => hb t (hTR.trans ht))
  let c := (q R - p R) / 2
  have hvsub : Integrable (fun t : Tail R => v t) :=
    (integrableOn_iff_comap_subtypeVal measurableSet_Ici).mp hir
  have hsmall : (∫ t : Tail R, ‖v t‖) ≤ 1 / 2 := by
    change (∫ t : Ici R, ‖v t‖) ≤ 1 / 2
    rw [integral_subtype (measurableSet_Ici (a := R)) (fun t : ℝ => ‖v t‖)]
    exact (hS R hSR).le
  have hu : ∀ t : Tail R, u t = downWeight R t * c -
      (∫ r : Tail R, greenKernel false t r * v r * u r) / 2 := by
    intro t
    change q t = (Real.exp (R - t) : ℂ) * c -
      (∫ r : Ici R, (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r * q r) / 2
    rw [integral_subtype (measurableSet_Ici (a := R))
      (fun r : ℝ => (Real.exp (-|(t : ℝ) - r|) : ℂ) * v r * q r)]
    exact hgreen t t.property
  have hz : Tendsto (fun t : ℝ => Complex.exp (t : ℂ) * u (tailClip R t))
      atTop (𝓝 0) := by
    apply hzero.congr'
    filter_upwards [eventually_ge_atTop R] with t ht
    change Complex.exp (t : ℂ) * q t = Complex.exp (t : ℂ) * q (max R t)
    rw [max_eq_right ht]
  have hu0 := bounded_green_zero_amplitude (fun t : Tail R => v t) hvsub hsmall c u hu hz
  have hq0 : ∀ t : ℝ, R ≤ t → q t = 0 := by
    intro t ht
    exact congrArg (fun f : Tail R →ᵇ ℂ => f ⟨t,ht⟩) hu0
  refine ⟨R + 1,by linarith,?_⟩
  intro t ht
  have htR : R < t := by linarith
  have heq : q =ᶠ[𝓝 t] (fun _ => (0 : ℂ)) := by
    filter_upwards [Ioi_mem_nhds htR] with x hx
    exact hq0 x (le_of_lt hx)
  have hd0 : HasDerivAt q 0 t := (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq heq
  exact ⟨hq0 t htR.le,(hq t (hTR.trans htR.le)).unique hd0⟩

end WP.Analysis.RealTailStable
