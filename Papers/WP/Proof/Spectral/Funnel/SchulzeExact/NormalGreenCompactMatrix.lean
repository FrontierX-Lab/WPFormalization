import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalRegularizedGreenChartPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralSourceSurfaceLift

/-! The signed original resolvent matrix coefficient is continuous in
the waist for fixed physical compact test profiles. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped MatrixGroups UpperHalfPlane InnerProductSpace NNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelWaistBorel WP.Geometry.HyperbolicModel

namespace WP.V5.Spectral.SchulzeExact

/-- Fixed real spectral parameters to the right of one give a single
continuous scalar profile for the difference of the two free kernels. -/
theorem exists_normal_regularized_green_profile (s w : ℝ) (hs : 1 < s) (hw : 1 < w) :
    ∃ (c : ℂ) (C : ℝ), 0 ≤ C ∧
      let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
        freeHyperbolicGreenProfile (w : ℂ) r) 0 c
      ContinuousOn P (Ici 0) ∧ ∀ r ≥ Real.log 4,
        ‖P r‖ ≤ C * Real.exp (-min s w * r) := by
  obtain ⟨c,hc⟩ := free_green_difference_continuous_diagonal s w hs hw
  obtain ⟨Cs,hCs,hsTail⟩ := free_hyperbolic_green_exp_bound s hs
  obtain ⟨Cw,hCw,hwTail⟩ := free_hyperbolic_green_exp_bound w hw
  refine ⟨c,Cs+Cw,add_nonneg hCs hCw,hc,?_⟩
  intro r hr
  have hr₀ : 0 < r := (Real.log_pos (by norm_num)).trans_le hr
  rw [Function.update_of_ne hr₀.ne']
  refine (norm_sub_le _ _).trans ?_
  calc
    _ ≤ Cs * Real.exp (-s*r) + Cw * Real.exp (-w*r) :=
      add_le_add (hsTail r hr) (hwTail r hr)
    _ ≤ Cs * Real.exp (-min s w*r) + Cw * Real.exp (-min s w*r) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left s w)) hr₀.le)) hCs)
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right s w)) hr₀.le)) hCw)
    _ = _ := (add_mul _ _ _).symm

/-- A compact physical test profile transported into the literal source
quotient at one waist with its support and exact coordinate readout. -/
structure NormalCompactGreenTest (p : ℝ≥0) (K : Set ℍ) (f : ℍ → ℂ) where
  value : ActualPDE.Surface (sourceGroup p) → ℂ
  continuous_value : Continuous value
  compactSupport_value : HasCompactSupport value
  zero_off_chart : ∀ q ∉ OrbitSurface.projection (sourceGroup p) '' K, value q = 0
  readout : ∀ x ∈ K, value (OrbitSurface.projection (sourceGroup p) x) = f x

theorem NormalCompactGreenTest.memLp {p : ℝ≥0} {K : Set ℍ} {f : ℍ → ℂ}
    (u : NormalCompactGreenTest p K f) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    MemLp u.value 2 (ActualPDE.surfaceArea (sourceGroup p)) := by
  dsimp only
  let : DiscreteTopology (sourceGroup p) := literalNormalSourceFamily.discrete p
  let : IsCancelSMul (sourceGroup p) ℍ := literalNormalSourceFamily.free p
  exact u.continuous_value.memLp_of_hasCompactSupport u.compactSupport_value

/-- The actual spherical Green operator on the same complete original
surface as the normalized source, including zero waist. -/
def literalSourceSphericalGreen (p : ℝ≥0) (s : ℝ) (hs : 1 < s) :
    let _ := literalNormalSourceFamily.discrete p
    let _ := literalNormalSourceFamily.free p
    ActualPDE.L2Space (sourceGroup p) →L[ℂ] ActualPDE.L2Space (sourceGroup p) := by
  let l := literalSourceSurfaceSL2Lift p
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete p
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free p
  exact originalGreenSphericalOperator (literalSourceSurfaceGroup p) l s hs

private theorem original_word_green_tsum (p : ℝ≥0) (P : ℝ → ℂ) (x y : ℍ) :
    (∑' g : sourceGroup p, P (dist x (g • y))) =
      ∑' j : FreeGroup Bool, P (dist x (wordMatrix (p : ℝ) j • y)) :=
  ((originalWordEquiv p).toEquiv.tsum_eq (fun g => P (dist x (g • y)))).symm

/-- Every pair of transported compact profiles has continuous original
signed negative-resolvent coefficients across the pinching parameter. -/
theorem continuous_actual_normal_signed_green_compact_matrix
    (T : Set ℝ≥0) (s w : ℝ) (hs : 1 < s) (hw : 1 < w)
    (K L : Set ℍ) (hK : IsCompact K) (hL : IsCompact L)
    (u₀ v₀ : ℍ → ℂ) (hu₀ : Continuous u₀) (hv₀ : Continuous v₀)
    (hInjK : ∀ p : T, InjOn (OrbitSurface.projection (sourceGroup p)) K)
    (hInjL : ∀ p : T, InjOn (OrbitSurface.projection (sourceGroup p)) L)
    (u : (p : T) → NormalCompactGreenTest p L u₀)
    (v : (p : T) → NormalCompactGreenTest p K v₀) :
    Continuous (fun p : T =>
      let _ := literalNormalSourceFamily.discrete (p : ℝ≥0)
      let _ := literalNormalSourceFamily.free (p : ℝ≥0)
      inner ℂ ((v p).memLp.toLp (v p).value)
        (literalSourceSphericalGreen p s hs ((u p).memLp.toLp (u p).value) -
          literalSourceSphericalGreen p w hw ((u p).memLp.toLp (u p).value))) := by
  obtain ⟨c,C,hC,hProfile,hTail⟩ := exists_normal_regularized_green_profile s w hs hw
  let P := Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
    freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  let F (p : ℝ≥0) := ∫ x in K ×ˢ L, star (v₀ x.1) *
    ((∑' j : FreeGroup Bool, P (dist x.1 (wordMatrix (p : ℝ) j • x.2))) * u₀ x.2)
    ∂(Measure.prod volume volume)
  have hMin : 1 < min s w := lt_min hs hw
  have hLog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hF : Continuous F := continuous_marked_exponential_green_profile_pair P hProfile
    (min s w) (Real.log 4) C hMin hLog hC hTail K L hK hL v₀ u₀ hv₀ hu₀
  apply (hF.comp continuous_subtype_val).congr
  intro q
  let p : ℝ≥0 := q
  let Γ := literalSourceSurfaceGroup p
  let l := literalSourceSurfaceSL2Lift p
  let : DiscreteTopology l.group := literalNormalSourceFamily.discrete p
  let : IsCancelSMul l.group ℍ := literalNormalSourceFamily.free p
  let U := u q
  let V := v q
  let π := OrbitSurface.projection l.group
  let k := orbitRegularizedGreenDifferenceKernel l.group P
  have hUp := (continuous_marked_exponential_green_profile P hProfile
    (min s w) (Real.log 4) C hMin hLog hC hTail).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : ℍ × ℍ => (p,x)))
  have hKernel : Continuous (Function.uncurry k) := by
    let hπ := OrbitSurface.isOpenQuotientMap_projection l.group
    apply (hπ.prodMap hπ).isQuotientMap.continuous_iff.mpr
    convert hUp using 1
    funext x
    change k (π x.1) (π x.2) = _
    rw [show k (π x.1) (π x.2) = _ from
      orbit_regularized_green_difference_projection l.group P x.1 x.2]
    exact original_word_green_tsum p P x.1 x.2
  obtain ⟨M₀,hM₀⟩ := (U.compactSupport_value.image U.continuous_value.norm).bddAbove
  have hM (z : ActualPDE.Surface l.group) : ‖U.value z‖ ≤ max M₀ 0 := by
    by_cases hz : z ∈ tsupport U.value
    · exact (hM₀ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
    · simpa only [image_eq_zero_of_notMem_tsupport hz,norm_zero] using le_max_right M₀ 0
  have hPair := actual_regularized_green_inner_compact_charts Γ l s w hs hw c hKernel
    K L hK hL (hInjK q) (hInjL q) U.value V.value U.continuous_value V.continuous_value
    U.compactSupport_value V.compactSupport_value U.memLp V.memLp (max M₀ 0) hM
    u₀ v₀ hu₀ hv₀ U.zero_off_chart V.zero_off_chart U.readout V.readout
  change F p = _
  rw [show inner ℂ (V.memLp.toLp V.value)
    (literalSourceSphericalGreen p s hs (U.memLp.toLp U.value) -
      literalSourceSphericalGreen p w hw (U.memLp.toLp U.value)) = _ from hPair]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => congrArg (fun z : ℂ => star (v₀ x.1) * (z * u₀ x.2))
    (original_word_green_tsum p P x.1 x.2).symm)

end WP.V5.Spectral.SchulzeExact
