import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.MomentLimits
import Papers.WP.Proof.RandomGeometry.PantsProbability

/-! Faithful fixed-genus Hide--Thomas concentration, restoring SAME actual
WP integration/collar/cut-forgetting coherence omitted from the weak draft.
The original physical unoriented N2 count, ALL fixed genera, and a common
positive c(L) chosen BEFORE genus are retained verbatim. This is a genuine
moment/variance argument; no desired count, moment or limit is a premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.V5.Task2.ShortCurves WP.V5.Stage1.FixedPants
open Filter MeasureTheory Set
open scoped Topology

/-- The original paper-facing fixed-genus theorem in its faithful normal
WP/curve/cut context. RG is ordinary forgetting/gluing coherence, genuinely
used to compare the original genus-zero one-curve catalogue to tuple cuts.
This does NOT prove the historical weak draft schema, which has a separately
verified relative empty-catalogue countermodel. -/
theorem faithful_ht_fixed_genus_pants (P : WP.PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (T : MulticurveTopology.{u,v,w,z} G H)
    (RG : MulticurveRestrictionGeometry G H T)
    (C : CollarGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (L : ℝ) (hL : 0 < L) (hshort : L < 2*Real.arsinh 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ g : ℕ,
      Tendsto (fun n : ℕ => (wpProbability G g n).real
        {X | c*n ≤ (planarCuspCount T X 2 L : ℝ)}) atTop (𝓝 1) := by
  let M : ℝ := (WP.xCritical/(2*Real.pi^2)/2)*(pantsBoundaryMass WP.y₀ L/2)
  have hM : 0 < M := mul_pos
    (div_pos (div_pos WP.Analysis.xCritical_pos_parameter (by positivity)) (by norm_num))
    (div_pos (pantsBoundaryMass_pos WP.y₀ L ⟨WP.y₀_pos.le,le_rfl⟩ hL) (by norm_num))
  refine ⟨M/2,half_pos hM,?_⟩
  intro g
  have hprob : ∀ᶠ n in atTop, IsProbabilityMeasure (wpProbability G g n) := by
    filter_upwards [eventually_ge_atTop (3:ℕ)] with n hn
    exact WP.V5.CoefficientsVolume.actual_wp_probability P G g n
      (by unfold WP.Stable; omega) (by omega)
  have hX : ∀ᶠ n in atTop, MemLp
      (fun X : G.Moduli g n (fun _ => 0) => (planarCuspCount T X 2 L : ℝ))
      2 (wpProbability G g n) := by
    filter_upwards [eventually_ge_atTop (7:ℕ)] with n hn
    exact original_count_memLp_two T RG C MI hn L hshort
  have hmean : Tendsto (fun n : ℕ =>
      (∫ X : G.Moduli g n (fun _ => 0), (planarCuspCount T X 2 L : ℝ)
        ∂wpProbability G g n) / (M*n)) atTop (𝓝 1) := by
    have h := (original_first_moment_limit T RG C MI g L hL.le hshort).div_const M
    convert h using 1
    · funext n; ring
    · congr 1
      exact (div_self hM.ne').symm
  have hsecond : Tendsto (fun n : ℕ =>
      (∫ X : G.Moduli g n (fun _ => 0),
        (planarCuspCount T X 2 L : ℝ)*((planarCuspCount T X 2 L : ℝ)-1)
          ∂wpProbability G g n) / (M*n)^2) atTop (𝓝 1) := by
    have h := (original_second_factorial_moment_limit T RG C MI g L hL.le hshort).div_const (M^2)
    convert h using 1
    · funext n; ring
    · congr 1
      exact (div_self (pow_ne_zero 2 hM.ne')).symm
  have ha : Tendsto (fun n : ℕ => M*(n:ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop hM tendsto_natCast_atTop_atTop
  have hdev := first_second_factorial_concentration_of_eventually
    (fun n => wpProbability G g n) hprob
    (fun n X => (planarCuspCount T X 2 L : ℝ)) hX (fun n => M*(n:ℝ)) ha hmean hsecond
      (1/2) (by norm_num)
  have hbad : Tendsto (fun n : ℕ => (wpProbability G g n).real
      {X | (planarCuspCount T X 2 L : ℝ) < (M/2)*n}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hdev
    filter_upwards [hprob,eventually_ge_atTop (1:ℕ)] with n hp hn
    let : IsProbabilityMeasure (wpProbability G g n) := hp
    refine measureReal_mono ?_ (by finiteness)
    intro X hsmall
    change (planarCuspCount T X 2 L : ℝ) < (M/2)*n at hsmall
    have hnR : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    have hden : 0 < M*(n:ℝ) := mul_pos hM hnR
    have hquot : (planarCuspCount T X 2 L : ℝ)/(M*n) < 1/2 :=
      (div_lt_iff₀ hden).mpr (by nlinarith only [hsmall])
    change (1/2:ℝ) ≤ |(planarCuspCount T X 2 L : ℝ)/(M*n)-1|
    have hh := neg_le_abs ((planarCuspCount T X 2 L : ℝ)/(M*n)-1)
    linarith
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop)).sub hbad
  simp only [sub_zero] at ht
  apply ht.congr'
  filter_upwards [hprob] with n hp
  let : IsProbabilityMeasure (wpProbability G g n) := hp
  have hm : MeasurableSet {X : G.Moduli g n (fun _ => 0) |
      (planarCuspCount T X 2 L : ℝ) < (M/2)*n} :=
    measurableSet_lt (original_count_real_measurable T RG C MI L hshort) measurable_const
  have he : {X : G.Moduli g n (fun _ => 0) |
      (M/2)*n ≤ (planarCuspCount T X 2 L : ℝ)} =
        {X | (planarCuspCount T X 2 L : ℝ) < (M/2)*n}ᶜ := by
    ext X
    change (M/2)*n ≤ (planarCuspCount T X 2 L : ℝ) ↔
      ¬ (planarCuspCount T X 2 L : ℝ) < (M/2)*n
    exact not_lt.symm
  rw [he, probReal_compl_eq_one_sub hm]

end WP.V5.Stage1.HTMoments
