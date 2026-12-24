import Papers.WP.Proof.RandomGeometry.V5Dense.NativeScoreCapVariance

/-! Original pairwise disjoint score-marked trials after deleting failures. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups Classical Topology
universe u v w z
namespace WP.V5.DenseCapCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.V5.EndpointWaists WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.Critical WP.RandomGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (MI : MirzakhaniIntegration G H T) (Col : CollarGeometry G H T)
  (ng : ℕ → ℕ)
  (labels : ∀ g, ∀ X : G.Moduli g (ng g) (fun _=>0), Fin (ng g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (ng g) X).surface).group)

local notation "C" g:max X:max R:max => NativeScoreCapCandidates A hc T (labels g) X R (Icc 1 2)
local notation "D" g:max X:max R:max => NativeScoreCapCandidates A hc T (labels g) X R (Ioc 1 2)
local notation "M" g:max => G.Moduli g (ng g) (fun _=>0)
local notation "μ" g:max => wpProbability G g (ng g)

private theorem native_score_compact_card_le {g : ℕ} (hg : 1 ≤ g) (X : M g) (R : ℝ) :
    Fintype.card (D g X R) ≤ Fintype.card (C g X R) := by
  let f (s : D g X R) : C g X R :=
    ⟨⟨s.1.val,by
      have h := s.1.property
      simp only [capScoreMarkIndices, Finset.mem_filter] at h ⊢
      exact ⟨h.1,⟨h.2.1.le,h.2.2⟩⟩⟩,s.2⟩
  apply Fintype.card_le_of_injective f
  intro p q h
  exact native_score_cap_waist_injective A hc T (labels g) hg X R (Ioc 1 2)
    (congrArg (fun v : C g X R => v.2.2.val.val 0) h)

/-- In each fixed score window the actual selection loses at most the
literal count shortfall, the nested-pair event, and the rejected-cap event. -/
theorem native_subcubic_disjoint_accepted_trials_fixed (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (k : ℕ) :
    ∀ᶠ g in atTop, ∀ (bad : ∀ X : M g, C g X R → Prop),
      (μ g) {X | ¬ ∃ f : Fin k → C g X R,
        Function.Injective f ∧ (∀ i, ¬bad X (f i)) ∧
        Pairwise (fun i j => Disjoint
          (nativeScoreCapChamber A hc T (labels g) X R (Icc 1 2) (f i))
          (nativeScoreCapChamber A hc T (labels g) X R (Icc 1 2) (f j)))}
          ≤ (μ g) {X | Fintype.card (D g X R) < k} +
            (μ g) {X | 0 < (nativeScoreCapNestedPairs A hc T (labels g) X R (Icc 1 2)).card} +
            (μ g) {X | ∃ s : C g X R, bad X s} := by
  let B₁ g := {X : M g | Fintype.card (D g X R) < k}
  let B₂ g := {X : M g |
    0 < (nativeScoreCapNestedPairs A hc T (labels g) X R (Icc 1 2)).card}
  let L g := R*2/(denseEpsilon g (ng g)*denseS P g (ng g))
  have hL : Tendsto L atTop (𝓝 0) := subcubic_physical_waist_zero P ng hn hsub R 2
  have hδ : 0 < (2:ℝ)*epsilon := by norm_num [epsilon]
  filter_upwards [hL.eventually_lt_const hδ,eventually_ge_atTop (1:ℕ),
    (dense_cusps_tendsto ng hn).eventually_ge_atTop 2] with g hL hg hn₂
  intro bad
  let B₃ := {X : M g | ∃ s : C g X R, bad X s}
  have hs : ∀ (X : M g) (s : C g X R), (A.model g (ng g) X).curves.length (s.2.2.val.val 0) ≤ L g := by
    intro X s
    have he := (dense_parameters_positive P g (ng g) hg hn₂).2.1
    have hS := (dense_parameters_positive P g (ng g) hg hn₂).2.2.2.2
    have hm := s.1.property
    simp only [capScoreMarkIndices, Finset.mem_filter] at hm
    refine (s.2.2.val.property.2.2.2 (0 : Fin 1)).trans ?_
    have heq : capScoreRadius P g (ng g) (s.1.val+2) R =
        R*capMark g (ng g) (s.1.val+2)/(denseEpsilon g (ng g)*denseS P g (ng g)) := by
      unfold capScoreRadius capMark
      field_simp [he.ne', hS.ne']
    rw [heq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2.2 hR) (mul_pos he hS).le
  refine (measure_mono (t := (B₁ g ∪ B₂ g) ∪ B₃) ?_).trans ?_
  · intro X hX
    by_contra h
    have h₃ : X ∉ B₃ := fun h₃ => h (.inr h₃)
    have h₁ : X ∉ B₁ g := fun h₁ => h (.inl (.inl h₁))
    have h₂ : X ∉ B₂ g := fun h₂ => h (.inl (.inr h₂))
    have h₁' : k ≤ Fintype.card (D g X R) := le_of_not_gt h₁
    have h₂' : (nativeScoreCapNestedPairs A hc T (labels g) X R (Icc 1 2)).card = 0 :=
      Nat.eq_zero_of_not_pos h₂
    have h₃' : (Finset.univ.filter (bad X)).card = 0 := by
      rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
      exact fun s hs => h₃ ⟨s,(Finset.mem_filter.mp hs).2⟩
    apply hX
    apply native_score_cap_retained_selection A hc T (labels g) X R (Icc 1 2)
      hg (L g) hL (hs X) (bad X) k
    rw [h₂',h₃',mul_zero,add_zero,add_zero]
    exact h₁'.trans (native_score_compact_card_le A hc T ng labels hg X R)
  · exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

include Slices MI Col in
/-- On a fixed sufficiently large score prefix, the WP shortfall for
actual disjoint accepted trials is bounded by the rejection probability
plus an arbitrarily small allowance for count and nesting. -/
theorem native_subcubic_disjoint_accepted_trials (hn : DenseGrowth ng)
    (hsub : Tendsto (fun g => (ng g:ℝ)/(g:ℝ)^3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (ng g)), SourceLabelsAgree A hc (labels g) W₀ hs)
    (k : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ g in atTop, ∀ (bad : ∀ X : M g, C g X R → Prop),
      (μ g) {X | ¬ ∃ f : Fin k → C g X R,
        Function.Injective f ∧ (∀ i, ¬bad X (f i)) ∧
        Pairwise (fun i j => Disjoint
          (nativeScoreCapChamber A hc T (labels g) X R (Icc 1 2) (f i))
          (nativeScoreCapChamber A hc T (labels g) X R (Icc 1 2) (f j)))}
          ≤ ENNReal.ofReal η + (μ g) {X | ∃ s : C g X R, bad X s} := by
  obtain ⟨R,hR,hCount⟩ := native_subcubic_fixed_score_cap_shortfall A hc T W₀ Slices MI Col
    ng labels hn hsub hLabels k (η/2) (by positivity)
  have hFixed := native_subcubic_disjoint_accepted_trials_fixed A hc T ng labels hn hsub R hR.le k
  have hNest := native_subcubic_score_nesting_tendsto_zero A hc T W₀ Slices MI Col ng hn hsub labels hLabels R hR.le
  have hpos : 0 < ENNReal.ofReal (η/2) := ENNReal.ofReal_pos.mpr (by positivity)
  refine ⟨R,hR,?_⟩
  filter_upwards [hCount,hFixed,hNest.eventually_lt_const hpos] with g hc hF hN
  intro bad
  exact (hF bad).trans (by
    calc
      _ ≤ (ENNReal.ofReal (η/2) + ENNReal.ofReal (η/2)) + (μ g) {X | ∃ s : C g X R, bad X s} :=
        add_le_add (add_le_add hc hN.le) le_rfl
      _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity), add_halves])

end WP.V5.DenseCapCount
