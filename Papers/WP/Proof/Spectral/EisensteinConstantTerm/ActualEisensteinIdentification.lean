import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualNormalizedRightWave
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMeromorphicScatteringFamily
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualCriticalGraphRegularity

/-! The original finite-area surface carries its width-one Eisenstein family
with the prescribed normal meromorphic and critical-line normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Filter Set MeasureTheory Metric
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal InnerProductSpace BigOperators
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Stage1.RegularizedHeat.SourceProposal
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

private theorem original_normal_matches_graph_after_initial
    {e E : ℂ → ℂ} (he : Meromorphic e) (hE : MeromorphicNFOn E univ)
    (hNear : ∀ᶠ s in 𝓝[≠] (1 + Complex.I : ℂ), 1 < s.re → e s = E s) :
    ∀ s₀ : ℂ, e =ᶠ[𝓝[≠] s₀] E := by
  let a : ℂ := 1 + Complex.I
  have ha : a.re = 1 := by norm_num [a, Complex.add_re]
  have hNear' : ∀ᶠ s in 𝓝 a, s ≠ a → 1 < s.re → e s = E s := by
    simpa only [mem_compl_iff, mem_singleton_iff] using eventually_nhdsWithin_iff.mp hNear
  obtain ⟨r,hr,hBall⟩ := eventually_nhds_iff_ball.mp hNear'
  let b := a + (r / 2 : ℝ)
  have hb : 1 < b.re := by
    change 1 < (a + ((r / 2 : ℝ) : ℂ)).re
    rw [Complex.add_re, ha, Complex.ofReal_re]
    linarith
  have hbBall : b ∈ ball a r := by
    rw [mem_ball, dist_eq_norm]
    change ‖a + ((r / 2 : ℝ) : ℂ) - a‖ < r
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hSeed : e =ᶠ[𝓝[≠] b] E := by
    have hBallNear : ∀ᶠ s in 𝓝 b, s ∈ ball a r := isOpen_ball.mem_nhds hbBall
    have hReNear : ∀ᶠ s in 𝓝 b, 1 < s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb
    have hN := hBallNear.and hReNear
    filter_upwards [hN.filter_mono nhdsWithin_le_nhds] with s hs
    apply hBall s hs.1 (fun hEq => ?_) hs.2
    exact (lt_irrefl (1 : ℝ)) (by simpa only [hEq,ha] using hs.2)
  let D := e - E
  have hD : MeromorphicOn D univ :=
    fun s hs => (he s).sub (hE hs).meromorphicAt
  have hOrder : meromorphicOrderAt D b = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr (hSeed.mono fun _ h => sub_eq_zero.mpr h)
  intro s₀
  exact (meromorphicOrderAt_eq_top_iff.mp
    (hD.meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
      (mem_univ b) (mem_univ s₀) hOrder)).mono fun _ h => sub_eq_zero.mp h

set_option maxHeartbeats 7400000 in
-- The same closed graph supplies the outgoing matrix, pointwise continuation and slice integrability.
/-- The original Eisenstein identification holds on the actual finite-area quotient. -/
theorem exists_actual_eisenstein_identification_with_cutoffs
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ ≠ ⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i < T) (hYT : T + 1 ≤ Y)
    (hY : 0 < Y) (hDeep : 1 / (2 * Real.sinh (1 / 4)) < Y) :
    ∃ E : Fin C.count → ℂ → Q → ℂ, EisensteinIdentification Γ C E := by
  classical
  obtain ⟨E,hI,hN,_⟩ := exists_actual_meromorphic_initial_eisenstein Γ C hG hArea hT hYT hY hDeep
  obtain ⟨U,hUinitial,hU⟩ := exists_actual_normalized_right_wave Γ C hG hArea hT
  obtain ⟨B,P,F,hB,hP,hF,hGraph,hZero,hForce,hRight⟩ :=
    exists_meromorphic_scattering_family_of_actual_right_waves Γ C hG hArea hT hYT hY hDeep U hU
  have hBoth (j : Fin C.count) (s₀ : ℂ) (hs₀ : s₀.re = 1 / 2) :
      Continuous (E j s₀) ∧ ∀ p, AnalyticAt ℂ (fun s => E j s p) s₀ := by
    have hUc (s : ℂ) (hs : 1 / 2 < s.re) (hi : s.im ≠ 0) : Continuous (U j s) :=
      continuous_of_zeroExtendedLift_continuousOn Γ (hU j s hs hi).1.continuousOn
    have hGerm (s₁ : ℂ) := (hGraph s₁).mono fun _ h => h j
    obtain ⟨L,hLeval,hLm,hMatch⟩ :=
      exists_meromorphic_graph_point_evaluations_near_source Γ C hG hArea j hT (U j) hUc
        (fun s i => B s i j) (fun i => hB i j) (fun s => P s j) (hP j) hGerm (hRight j)
    let e (p : Q) (s : ℂ) := L p (P s j) + originalIncomingCuspWave Γ C j s T p +
      ∑ i, B s i j * originalIncomingCuspWave Γ C i (1 - s) T p
    have hEeqU (p : Q) (s : ℂ) (hs : 1 < s.re) : U j s p = E j s p := by
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
      rw [hUinitial j s hs, original_initialEisenstein_projection]
      exact (hI j s hs z).2.symm
    have heEq (p : Q) (s₁ : ℂ) : e p =ᶠ[𝓝[≠] s₁] (fun s => E j s p) := by
      apply original_normal_matches_graph_after_initial (hLm p) (hN j p) _ s₁
      filter_upwards [hMatch p] with s hs hRe
      exact hs.trans (hEeqU p s hRe)
    obtain ⟨G,b,hGa,hba,hGG,hGEq,hbEq⟩ := actual_critical_graph_analytic_germ Γ C hG hArea
      hT hYT hY hDeep F hF B hB P hP hGraph hZero hForce s₀ hs₀ j
    let Ecritical (p : Q) (s : ℂ) := L p (G s) + originalIncomingCuspWave Γ C j s T p +
      ∑ i, b i s * originalIncomingCuspWave Γ C i (1 - s) T p
    have hA (p : Q) : AnalyticAt ℂ (Ecritical p) s₀ := by
      apply (((L p).analyticAt (G s₀)).comp hGa).add
        (original_incoming_cusp_wave_analyticAt Γ C j (hT j) p s₀) |>.add
      apply Finset.analyticAt_fun_sum
      intro i hi
      exact (hba i).mul
        ((original_incoming_cusp_wave_analyticAt Γ C i (hT i) p (1 - s₀)).comp
          (analyticAt_const.sub analyticAt_id))
    have hExact (p : Q) : Ecritical p =ᶠ[𝓝 s₀] (fun s => E j s p) := by
      apply ((hA p).meromorphicNFAt.eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        (hN j p (mem_univ s₀))).mp
      have he : e p =ᶠ[𝓝[≠] s₀] Ecritical p := by
        filter_upwards [hGEq, eventually_all.mpr hbEq] with s hG' hb'
        have hsum : (∑ i, B s i j * originalIncomingCuspWave Γ C i (1 - s) T p) =
            ∑ i, b i s * originalIncomingCuspWave Γ C i (1 - s) T p :=
          Finset.sum_congr rfl fun i _ => by rw [hb' i]
        simp only [e, Ecritical, hsum, hG']
      exact he.symm.trans (heEq p s₀)
    refine ⟨?_, fun p => (hA p).congr (hExact p)⟩
    obtain ⟨u,hu,huAe⟩ := actual_graph_pair_has_continuous_representative Γ hG (G s₀) hGG
    have hEu (p : Q) : E j s₀ p = u p + originalIncomingCuspWave Γ C j s₀ T p +
        ∑ i, b i s₀ * originalIncomingCuspWave Γ C i (1 - s₀) T p := by
      rw [← (hExact p).eq_of_nhds]
      change L p (G s₀) + _ + _ = u p + _ + _
      rw [hLeval p (G s₀) hGG u hu huAe]
    have hIn : Continuous (originalIncomingCuspWave Γ C j s₀ T) :=
      continuous_of_zeroExtendedLift_continuousOn Γ
        (original_incoming_cusp_wave_smooth Γ C j s₀ (hT j)).continuousOn
    have hOut (i : Fin C.count) : Continuous (originalIncomingCuspWave Γ C i (1 - s₀) T) :=
      continuous_of_zeroExtendedLift_continuousOn Γ
        (original_incoming_cusp_wave_smooth Γ C i (1 - s₀) (hT i)).continuousOn
    rw [funext hEu]
    exact (hu.add hIn).add (continuous_finsetSum _ fun i _ => continuous_const.mul (hOut i))
  refine ⟨E,hI,hN,fun j p s hs => (hBoth j s hs).2 p,?_⟩
  intro i j s hs
  let y : {y : ℝ // 0 < y} := ⟨1,by norm_num⟩
  have hUp : Continuous (fun t : ℝ => Cusps.upperPoint t y) := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    exact Complex.continuous_ofReal.add continuous_const
  have hPoint : Continuous (fun t : ℝ => Cusps.horocyclePoint Γ (C.scaling i) t y) :=
    (OrbitSurface.continuous_projection Γ).comp
      ((isometry_smul ℍ (C.scaling i)).continuous.comp hUp)
  exact ((hBoth j s hs).1.comp hPoint).continuousOn.integrableOn_compact isCompact_Icc

/-- Any original finite-area quotient with its actual cusp atlas supplies
the entire original Eisenstein identification. -/
theorem exists_actual_eisenstein_identification (hArea : μ univ ≠ ⊤) :
    ∃ E : Fin C.count → ℂ → Q → ℂ, EisensteinIdentification Γ C E := by
  classical
  let T : ℝ := (∑ i, C.height i) + 1
  have hT (i : Fin C.count) : C.height i < T := by
    have hi : C.height i ≤ ∑ k, C.height k :=
      Finset.single_le_sum (fun k _ => (C.height_pos k).le) (Finset.mem_univ i)
    linarith [show T = (∑ k, C.height k) + 1 from rfl]
  let d : ℝ := 1 / (2 * Real.sinh (1 / 4))
  let Y := max (T + 1) (max d 0) + 1
  have hYT : T + 1 ≤ Y := by dsimp [Y]; linarith [le_max_left (T + 1) (max d 0)]
  have hY : 0 < Y := by
    dsimp [Y]
    linarith [le_max_right d (0 : ℝ), le_max_right (T + 1) (max d 0)]
  have hDeep : d < Y := by
    dsimp [Y]
    linarith [le_max_left d (0 : ℝ), le_max_right (T + 1) (max d 0)]
  exact exists_actual_eisenstein_identification_with_cutoffs Γ C
    (closedDifferentialGraph_singleValued Γ) hArea hT hYT hY hDeep

#print axioms exists_actual_eisenstein_identification

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
