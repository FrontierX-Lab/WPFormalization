import Papers.WP.Proof.Local.GenuineCutModuli.NonemptyMarkedLength
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.ExceptionalLengthMoments
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPJointSource

/-! The rank-one physical length law on the actual WP family, including
the once-punctured torus and closed genus two. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal NNReal

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.TrueCutClassical WP.V5.Stage1.TrueCutRecording WP.V5.AnnularMean

local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "hc₀" => actual_wp_ambient_complete_of_cohomological_comparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

private theorem rank_one_length_integral {P : PsiTheory} {G : WeilPeterssonGeometry.{0, 0} P}
    {n : ℕ} (D : MulticurveCutData n 1)
    (f : ℝ → ℝ≥0∞) (W : ℝ) (hoff : ∀ t, W < t → f t = 0) :
    (∫⁻ x in {x : Fin 1 → ℝ | ∀ i, 0 < x i ∧ x i ≤ W},
      f (x 0) * ENNReal.ofReal (D.volumeProduct G x) * ∏ i, ENNReal.ofReal (x i)) =
      ∫⁻ L in Ioi 0, f L * ENNReal.ofReal (L * D.volumeProduct G (fun _ => L)) := by
  let U := {x : Fin 1 → ℝ | ∀ i, 0 < x i ∧ x i ≤ W}
  let F (L : ℝ) := f L * ENNReal.ofReal (L * D.volumeProduct G (fun _ => L))
  let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hp : MeasurePreserving e volume volume :=
    measurePreserving_piUnique (fun _ : Fin 1 => volume)
  have hpre : e ⁻¹' Ioc 0 W = U := by
    ext x
    change (0 < x 0 ∧ x 0 ≤ W) ↔ ∀ i, 0 < x i ∧ x i ≤ W
    exact ⟨fun h i => Fin.eq_zero i ▸ h, fun h => h 0⟩
  have hU : MeasurableSet U := hpre ▸ e.measurable measurableSet_Ioc
  calc
    _ = ∫⁻ x in U, F (e x) := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hU] with x hx
      have hx' : (fun _ : Fin 1 => x 0) = x := funext (fun i => Fin.eq_zero i ▸ rfl)
      change _ = f (x 0) * ENNReal.ofReal (x 0 * D.volumeProduct G (fun _ => x 0))
      rw [Fin.prod_univ_one, hx', ENNReal.ofReal_mul (hx 0).1.le]
      ac_rfl
    _ = ∫⁻ L in Ioc 0 W, F L := by
      rw [← hpre, ← lintegral_indicator (e.measurable measurableSet_Ioc),
        ← lintegral_indicator measurableSet_Ioc]
      exact hp.lintegral_comp_emb e.measurableEmbedding ((Ioc 0 W).indicator F)
    _ = ∫⁻ L in Ioi 0, F L := by
      rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro L
      by_cases h : L ≤ W
      · simp only [indicator, mem_Ioc, mem_Ioi, h, and_true]
      · have hz : F L = 0 := by simp [F, hoff L (lt_of_not_ge h)]
        simp [indicator, hz]

set_option maxHeartbeats 3000000 in
-- The geometric window and its child disintegration have the same dependent source.
/-- Exact single-waist formula for all stable ambient types on bounded length windows. -/
theorem actual_rank_one_wp_length_integral {g n : ℕ} (st : Stable g n)
    (o : (T₀).Orbit g n 1) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (W : ℝ) (hoff : ∀ t, W < t → f t = 0) :
    (∫⁻ X, (T₀).orbitSum o (fun x => f (x 0)) X ∂(G₀).wpMeasure g n (fun _ => 0)) =
      (T₀).coefficient o * ∫⁻ L in Ioi 0,
        f L * ENNReal.ofReal (L * ((T₀).cut o).volumeProduct G₀ (fun _ => L)) := by
  let β := actualCanonicalWPWindowCuspLabels I₀ h₀ g n st
  let F (x : Fin 1 → ℝ) := f (x 0)
  have hF : Measurable F := hf.comp (measurable_pi_apply 0)
  have hwin : {x : Fin 1 → ℝ | ∀ i, x i ≤ W}.indicator F = F := by
    funext x
    by_cases h : x 0 ≤ W
    · have hm : x ∈ {x : Fin 1 → ℝ | ∀ i, x i ≤ W} := fun i => Fin.eq_zero i ▸ h
      exact indicator_of_mem hm F
    · have hn : x ∉ {x : Fin 1 → ℝ | ∀ i, x i ≤ W} := fun hh => h (hh 0)
      exact (indicator_of_notMem hn F).trans (hoff _ (lt_of_not_ge h)).symm
  have he : (T₀).orbitSum o F = trueShapeLengthSum A₀ hc₀ β ((T₀).cut o) W F := by
    funext X
    have h := actual_orbitSum_eq_physical_window AC₀ o β X W
      (actual_canonical_WP_window_descriptor_iff_orbit I₀ h₀ st o X) F
    rw [hwin] at h
    exact h
  have hInt := (marked_length_cut_nonempty_all_signatures A₀ hc₀ W₀ J₀ β st
    (actual_canonical_WP_window_source_labels I₀ h₀ g n st) 0 ((T₀).cut o)
    ((T₀).cut_stable o) ((T₀).cut_connected o) ((T₀).cut_euler o) W F hF).2
  change (∫⁻ X, (T₀).orbitSum o F X ∂(G₀).wpMeasure g n (fun _ => 0)) = _
  rw [he]
  exact hInt.trans (congrArg (fun t => (T₀).coefficient o * t)
    (rank_one_length_integral (G := G₀) ((T₀).cut o) f W hoff))

/-- The two exceptional continuous tests follow from the same physical length law. -/
theorem actual_exceptional_waist_continuous_input : ExceptionalWaistContinuousInput T₀ := by
  intro g n hsmall o f hf hs
  have st : Stable g n := by
    rcases hsmall with h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> decide
  obtain ⟨W, hW⟩ := (show IsCompact (tsupport f) from hs).bddAbove
  have hmeas : Measurable (fun L => (f L : ℝ≥0∞)) := by fun_prop
  apply actual_rank_one_wp_length_integral st o _ hmeas W
  intro t ht
  have hz : f t = 0 := by
    by_contra hn
    exact ht.not_ge (hW (subset_closure (show t ∈ Function.support f from hn)))
  simp [hz]

end WP.V5.GenuineChildCut
