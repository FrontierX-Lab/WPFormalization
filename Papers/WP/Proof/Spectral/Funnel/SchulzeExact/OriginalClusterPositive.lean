import Papers.WP.Proof.Geometry.ActualPantsGeneratingPair.FigureEight
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalClusterMoments

/-! The waist and figure eight give strict excess for the physical spectrum. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups NNReal ENNReal CompactlySupported Topology
namespace WP.V5.Spectral.SchulzeExact
open WP.Probability WP.V5.Spectral.FunnelWaistBorel
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.ActualOrientedPrimitive WP.External.HyperbolicPacking
open WP.V5.Spectral.FunnelPingPongProof

open WP.External.PantsCluster Filter

open WP.V5.Stage1.PantsGeneratingPair WP.V5.Task2.CriticalMoving
open WP.V5.Local WP.V5.Local.Representation
open WP.Critical.PantsCluster (figureEight_small_waist criticalPantsLengthIntensity_Ioo_pos)
open WP.External ProbabilityTheory

local instance physicalFree (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ :=
  literalNormalSourceFamily.free s

private theorem paired_curves (s : ℝ) (hs : 0 < s)
    (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ]
    (he : Γ = (sourceHom (2 * Real.cosh (s / 4))).range) :
    ∃ a b : Classes.Primitive Γ, a ≠ b ∧
      Classes.length Γ a = 2 * Real.arcosh (2 + Real.cosh (s / 2)) ∧
      Classes.length Γ b = s := by
  subst Γ
  let w := 2 * Real.cosh (s / 4)
  have hw : 2 < w := source_waist_parameter_gt_two s hs
  refine ⟨figureEightClass w hw, WP.V5.Stage1.PantsGeneratingPair.wordClass w hw 1 le_rfl,
    figureEight_class_ne_waist s hs, ?_, ?_⟩
  · exact (figureEightClass_translationLength w hw).trans (figureEight_actual_length s hs)
  · exact (WP.V5.Stage1.PantsGeneratingPair.wordClass_length w hw 1 le_rfl).trans
      (actual_waist_length s hs)

lemma windowMultiplicity_ge_two (L s : ℝ≥0) (hs : 0 < s) (hsL : s ≤ L)
    (hfig : 2 * Real.arcosh (2 + Real.cosh ((s : ℝ) / 2)) ≤ L) :
    2 ≤ windowMultiplicity L s := by
  obtain ⟨a, b, hab, ha, hb⟩ := paired_curves s hs (sourceGroup s)
    (twoParabolicSLGroup_eq_range _)
  let T := {γ : Classes.Primitive (sourceGroup s) //
    Real.toNNReal (Classes.length (sourceGroup s) γ) ∈ Iic L}
  let x : T := ⟨a, Real.toNNReal_le_iff_le_coe.mpr (ha.trans_le hfig)⟩
  let y : T := ⟨b, Real.toNNReal_le_iff_le_coe.mpr (hb.trans_le (by exact_mod_cast hsL))⟩
  have hxy : x ≠ y := fun h => hab (congrArg Subtype.val h)
  obtain ⟨_, _, hu, _, _, hfin⟩ := uniform_original_primitive_count s
  have h := (hfin s hu L (by exact_mod_cast hs.trans_le hsL)).1
  let : Finite T := (h.subset fun _ hγ => Real.toNNReal_le_iff_le_coe.mp
    (show Real.toNNReal _ ≤ L from hγ)).to_subtype
  let f : Bool → T := fun i => if i then x else y
  have hi : Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f, hxy, Ne.symm hxy]
  have hcard : 2 ≤ Nat.card T := by simpa using Nat.card_le_card_of_injective f hi
  rw [windowMultiplicity_pos L s hs, (original_two_cusp_core_identification _).2.2.2]
  change 2 ≤ (originalPantsSpectrum s (Iic L)).toReal
  rw [originalPantsSpectrum, WP.RandomGeometry.sum_dirac_apply_eq_natCard _ _ measurableSet_Iic,
    ENNReal.toReal_natCast]
  exact_mod_cast hcard

lemma clusterWindow_excess_pos
    (c : ℝ) (hc : 0 < c) (L : ℝ≥0) (hL : 2 * Real.arcosh 3 < L) :
    0 < ∫ s, windowMultiplicity L s * (windowMultiplicity L s - 1)
      ∂criticalPantsLengthIntensity c := by
  have hn (s : ℝ≥0) : 0 ≤ windowMultiplicity L s * (windowMultiplicity L s - 1) := by
    obtain ⟨n,hn⟩ := windowMultiplicity_nat L s
    rw [hn]
    rcases Nat.eq_zero_or_pos n with hz | hp
    · simp [hz]
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hp
      positivity
  have hi : Integrable (fun s => windowMultiplicity L s * (windowMultiplicity L s - 1))
      (criticalPantsLengthIntensity c) := by
    have he : (fun s => windowMultiplicity L s * (windowMultiplicity L s - 1)) =
        fun s => (windowMultiplicity L s)^2 - windowMultiplicity L s := by funext s; ring
    rw [he]
    exact (windowMultiplicity_sq_integrable L _).sub
      (windowMultiplicity_integrable L _)
  apply (integral_pos_iff_support_of_nonneg hn hi).mpr
  obtain ⟨ε,hε,hsmall⟩ := figureEight_small_waist L hL
  let e : ℝ≥0 := ⟨ε,hε.le⟩
  apply (criticalPantsLengthIntensity_Ioo_pos c hc e (by exact_mod_cast hε)).trans_le
  apply measure_mono
  intro s hs
  obtain ⟨hsL,hfig⟩ := hsmall s (by exact_mod_cast hs.1) (by exact_mod_cast hs.2)
  have hm := windowMultiplicity_ge_two L s hs.1 (by exact_mod_cast hsL.le) hfig.le
  have hp : 0 < windowMultiplicity L s * (windowMultiplicity L s - 1) :=
    mul_pos (by linarith) (by linarith)
  exact hp.ne'

end WP.V5.Spectral.SchulzeExact
