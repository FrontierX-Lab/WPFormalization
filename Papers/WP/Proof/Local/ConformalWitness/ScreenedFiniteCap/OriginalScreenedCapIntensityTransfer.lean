import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapIntensityLimit
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeInsideScreenTransfer

/-! The original compact-screen ball transfer identifies the expectation
under the paper's limiting rooted law with the same marked intensity. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal NNReal Topology
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))
  (σ : Set (TotalModuli (W.typeData 0 (j + 3) hCap).referencePeripheral (oneWaistFace (j + 2))))

local notation "R" => W.typeData 0 (j + 3) hCap
local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Z" => oneWaistFace (j + 2)

set_option maxHeartbeats 2300000 in
-- The integral uses the original fixed-length kernel and its finite area.
open scoped Classical in
private theorem local_screened_marked_integral_ne_top (lam : ℝ) (hlam : 0 ≤ lam) (d L t : ℝ) :
    originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
      (originalScreenedCapMarkTest R σ d L t) ≠ ⊤ := by
  let μ := orderedLengthMeasure 1 L
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure 1 L
  let ρ := localCapWaistDensity P G lam j
  let C := ENNReal.ofReal (localFiniteCapArea j)
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
    ((local_cap_waist_density_continuousOn P G lam hlam j).mono
      (Icc_subset_Ici_self : Icc 0 L ⊆ Ici 0))).bddAbove
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal B * C * μ univ)
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (measure_lt_top μ univ)).ne ?_
  rw [originalCapMarkedIntegral, ← lintegral_const (μ := μ)]
  apply lintegral_mono_ae
  have hBox : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L := ae_restrict_mem (measurableSet_physicalBox 1 L)
  filter_upwards [hBox] with x hx
  refine mul_le_mul (ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem ρ ⟨(x.property 0).le, hx 0⟩)))
    ?_ zero_le zero_le
  let : IsProbabilityMeasure (originalCapMarkMeasure Jcap (oneWaistLengthFace (j + 2) x)) :=
    original_cap_mark_measure_probability Jcap _
  refine (lintegral_mono (g := fun _ => C) (fun Y => ?_)).trans_eq (by simp)
  unfold originalScreenedCapMarkTest Set.indicator
  split_ifs
  · exact tsub_le_self
  · exact zero_le

set_option maxHeartbeats 2300000 in
-- The expectation limit compares two actual quotient and frame integrals.
open scoped Classical in
/-- On the original annealed limiting rooted law, a compactly screened
cap count has the same marked expectation computed from (X.2). -/
theorem actual_limit_native_screened_expectation_eq_marked_integral
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (hCompact : IsCompact σ) (hσ : MeasurableSet σ)
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L t : ℝ) (hd : 0 < d) (hL : 0 ≤ L) (ht : 0 ≤ t) :
    let N := nativeOpenCapRootCount
      (fun p => groupInIntrinsicFrickeScreen ref Z σ (waistSideGroup p) ∧
        ¬waistSideDeepCusp p t) j d L
    (∫⁻ Γ, N Γ ∂η) =
      originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
        (originalScreenedCapMarkTest R σ d L t) := by
  let N := nativeOpenCapRootCount
    (fun p => groupInIntrinsicFrickeScreen ref Z σ (waistSideGroup p) ∧
      ¬waistSideDeepCusp p t) j d L
  let J := originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
    (originalScreenedCapMarkTest R σ d L t)
  obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators R
  obtain ⟨D, hD, hBound⟩ :=
    compact_actual_fricke_screen_retained_bound R Z σ hCompact (j + 2) d L t hd ht
  let r : ℝ≥0 := ⟨D + L + 2, by positivity⟩
  obtain ⟨M, F, _, hM, hBall⟩ :=
    intrinsic_rooted_fricke_count_has_Borel_ball_observable ref Z σ C b hb hσ
    (j + 2) d L t D ht hD hL hBound r rfl
  have hPoint (Γ : SurfaceGroup) : N Γ ≤ (M : ℝ≥0∞) := by
    have hCount := native_accepted_cap_root_count_eq_intrinsic_screen R Z σ Γ
      (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) d L t D ht hBound
    dsimp only [N]
    rw [hCount, ← hBall Γ]
    exact Nat.cast_le.mpr (hM _)
  have hN : (∫⁻ Γ, N Γ ∂η) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top M)
      ((lintegral_mono hPoint).trans_eq (by simp))
  have hJ : J ≠ ⊤ := local_screened_marked_integral_ne_top A hc W S j hCap Jcap σ lam hlam.le d L t
  have hNative := (actual_wp_native_accepted_cap_count_and_hit_tendsto SB R Z σ C
    hCompact hσ d L t hd hL ht lam η hA gs ns hs hpos hg hDensity).1
  have hTest := actual_wp_native_screened_expectation_marked_tendsto A hc W S j hCap Jcap σ hσ b hb
    gs ns hs hg lam hlam hDensity d L t hL ht
  change (∫⁻ Γ, N Γ ∂η) = J
  have hReal : (∫⁻ Γ, N Γ ∂η).toReal = J.toReal :=
    tendsto_nhds_unique ((ENNReal.continuousAt_toReal hN).tendsto.comp hNative) hTest
  exact (ENNReal.ofReal_toReal hN).symm.trans
    ((congrArg ENNReal.ofReal hReal).trans (ENNReal.ofReal_toReal hJ))

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
