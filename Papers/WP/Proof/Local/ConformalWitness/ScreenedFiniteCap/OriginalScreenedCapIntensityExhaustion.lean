import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapIntensityTransfer
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.NativeCapFrickeExhaustion

/-! Monotone removal of the original Fricke and cusp-depth marks
in the exact screened fixed-type rooted expectation. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal Topology UpperHalfPlane
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.V5.ActualCutFibres
open WP.V5.ActualSupportRegularity WP.Topology.StandardOrientable

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))
  (Jcap : JointBorderedTypeSource (S.typeSource 0 (j + 3) hCap) (oneWaistFace (j + 2)))

local notation "R" => W.typeData 0 (j + 3) hCap
local notation "ref" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Z" => oneWaistFace (j + 2)
local notation "Marks" => TotalModuli ref Z

open scoped Classical in
private theorem screened_cap_weight_monotone :
    Monotone fun i : ℕ => ENNReal.ofReal (localFiniteCapArea j) -
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-(i : ℝ))) := by
  intro a b hab
  apply tsub_le_tsub_left
  gcongr

open scoped Classical in
private theorem screened_cap_weight_tendsto :
    Tendsto (fun i : ℕ => ENNReal.ofReal (localFiniteCapArea j) -
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-(i : ℝ)))) atTop
        (𝓝 (ENNReal.ofReal (localFiniteCapArea j))) := by
  have hExp : Tendsto (fun i : ℕ => Real.exp (-(i : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hTail : Tendsto (fun i : ℕ => ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-(i : ℝ))))
      atTop (𝓝 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hExp.const_mul ((j : ℝ) + 2))
  simpa only [tsub_zero, Function.comp_def] using
    ((ENNReal.continuous_sub_left ENNReal.ofReal_ne_top).tendsto 0).comp hTail

set_option maxHeartbeats 2600000 in
-- The screened test elaborates the original marked quotient and reindexing.
open scoped Classical in
private theorem original_screened_mark_test_representation
    (τ : Set Marks) (d L t : ℝ) (x : PositiveLengths 1)
    (ρ : TotalRepresentation ref Z) :
    originalScreenedCapMarkTest R τ d L t (x,(Quot.mk _ ρ : Marks)) =
      if x.val 0 ∈ Icc d L ∧
        groupInIntrinsicFrickeScreen ref Z τ (totalRepresentedCoreGroup ref ρ).val then
        ENNReal.ofReal (localFiniteCapArea j) - ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t))
      else 0 := by
  have hRead :
      totalModuliScalar ref (offIntrinsicFrickeScreen ref τ)
        (offIntrinsicFrickeScreen_conjugate ref τ)
        Z (Quot.mk _ ρ) = offIntrinsicFrickeScreen ref τ (totalRepresentedCoreGroup ref ρ) := rfl
  unfold originalScreenedCapMarkTest
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hRead, offIntrinsicFrickeScreen]
  by_cases hΓ : groupInIntrinsicFrickeScreen ref Z τ (totalRepresentedCoreGroup ref ρ).val
  · simp only [hΓ, ite_true, and_true]
  · simp only [hΓ, ite_false, one_ne_zero, and_false]

set_option maxHeartbeats 2600000 in
-- Monotonicity unfolds the original weighted cap-mark test.
open scoped Classical in
private theorem original_screened_mark_profile_mono (σ : ℕ → Set Marks) (hMono : Monotone σ)
    (d L : ℝ) (x : PositiveLengths 1) (Y : Marks) :
    Monotone (fun i : ℕ => originalScreenedCapMarkTest R (σ i) d L (i : ℝ) (x, Y)) := by
  induction Y using Quot.inductionOn with
  | h ρ =>
    intro a b hab
    let Γ := (totalRepresentedCoreGroup ref ρ).val
    dsimp only
    rw [original_screened_mark_test_representation A hc W j hCap,
      original_screened_mark_test_representation A hc W j hCap]
    change (if x.val 0 ∈ Icc d L ∧ groupInIntrinsicFrickeScreen ref Z (σ a) Γ then _ else 0) ≤
      (if x.val 0 ∈ Icc d L ∧ groupInIntrinsicFrickeScreen ref Z (σ b) Γ then _ else 0)
    by_cases hx : x.val 0 ∈ Icc d L
    · by_cases hΓ : groupInIntrinsicFrickeScreen ref Z (σ a) Γ
      · have hΓ' := groupInIntrinsicFrickeScreen_mono ref Z (hMono hab) Γ hΓ
        simpa only [hx, true_and, hΓ, hΓ', ite_true] using screened_cap_weight_monotone j hab
      · simp only [hΓ, hx, true_and, ite_false, zero_le]
    · simp only [hx, false_and, ite_false, le_refl]

set_option maxHeartbeats 2600000 in
-- The exhaustion identifies the same pointwise suprema of marked profiles.
open scoped Classical in
private theorem original_screened_mark_profile_sup (σ : ℕ → Set Marks) (hMono : Monotone σ)
    (hExhaust : (⋃ i, σ i) = univ)
    (d L : ℝ) (x : PositiveLengths 1) (Y : Marks) :
    (⨆ i : ℕ, originalScreenedCapMarkTest R (σ i) d L (i : ℝ) (x, Y)) =
      if x.val 0 ∈ Icc d L then ENNReal.ofReal (localFiniteCapArea j) else 0 := by
  induction Y using Quot.inductionOn with
  | h ρ =>
    let Γ := (totalRepresentedCoreGroup ref ρ).val
    let Y : Marks := Quot.mk _ ρ
    by_cases hx : x.val 0 ∈ Icc d L
    · rw [ite_eq_left hx]
      apply tendsto_nhds_unique
        (tendsto_atTop_iSup (original_screened_mark_profile_mono A hc W j hCap σ hMono d L x Y))
      apply (screened_cap_weight_tendsto j).congr'
      obtain ⟨q, hq⟩ := mem_iUnion.mp (hExhaust.symm ▸ mem_univ Y)
      filter_upwards [eventually_ge_atTop q] with i hi
      have hΓ : groupInIntrinsicFrickeScreen ref Z (σ i) Γ := Or.inl ⟨ρ, hMono hi hq, rfl⟩
      change _ = originalScreenedCapMarkTest R (σ i) d L (i : ℝ) (x,(Quot.mk _ ρ : Marks))
      rw [original_screened_mark_test_representation A hc W j hCap]
      exact (ite_eq_left ⟨hx, hΓ⟩).symm
    · rw [ite_eq_right hx]
      have hZero (i : ℕ) : originalScreenedCapMarkTest R (σ i) d L (i : ℝ) (x, Y) = 0 := by
        unfold originalScreenedCapMarkTest Set.indicator
        split_ifs with h
        · exact (hx h.1).elim
        · rfl
      change (⨆ i, originalScreenedCapMarkTest R (σ i) d L (i : ℝ) (x, Y)) = 0
      simp only [hZero, iSup_const]

set_option maxHeartbeats 2600000 in
-- The monotone integral uses the length-dependent mark measure and its original total area.
open scoped Classical in
/-- On the actual original WP mark family, exhausting the intrinsic
screens restores the full cap area on the same physical length interval. -/
theorem original_cap_marked_integral_sup_eq_full_area (σ : ℕ → Set Marks) (hMono : Monotone σ)
    (hSets : ∀ i, MeasurableSet (σ i)) (hExhaust : (⋃ i, σ i) = univ)
    {m : ℕ} (b : Fin m → Deck (R).reference.val) (hb : Subgroup.closure (range b) = ⊤)
    (lam : ℝ) (hlam : 0 ≤ lam) (d L : ℝ) :
    (⨆ i : ℕ, originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
      (originalScreenedCapMarkTest R (σ i) d L (i : ℝ))) =
      ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ x : PositiveLengths 1, if x.val 0 ∈ Icc d L then
          ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
          else 0 ∂orderedLengthMeasure 1 L := by
  let F (i : ℕ) := originalScreenedCapMarkTest R (σ i) d L (i : ℝ)
  let ρ (x : PositiveLengths 1) := ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
  let κ := originalCapMarkKernel Jcap
  have hv : Continuous (fun x : PositiveLengths 1 => x.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((local_cap_waist_density_continuousOn P G lam hlam j).comp_continuous hv
      (fun x => (x.property 0).le)).measurable
  have hTF (i : ℕ) : Measurable (F i) := by
    have hOff := totalScalar_measurable_of_quotient_borel ref
      (offIntrinsicFrickeScreen ref (σ i)) (offIntrinsicFrickeScreen_conjugate ref (σ i))
      (measurable_offIntrinsicFrickeScreen ref (σ i) b hb (hSets i)) Z
      (totalQuotientBorel_of_classical ref Z)
    apply measurable_const.indicator
    exact (measurableSet_Icc.preimage (hv.measurable.comp measurable_fst)).inter
      ((measurableSet_singleton (0 : ℝ≥0∞)).preimage (hOff.comp measurable_snd))
  have hMon i i' (hi : i ≤ i') (x : PositiveLengths 1) (Y : Marks) : F i (x, Y) ≤ F i' (x, Y) :=
    original_screened_mark_profile_mono A hc W j hCap σ hMono d L x Y hi
  have hMonOuter : Monotone (fun i x => ρ x * ∫⁻ Y, F i (x, Y) ∂κ x) := by
    intro i i' hii x
    exact mul_le_mul_of_nonneg_left (lintegral_mono (hMon i i' hii x)) zero_le
  have hMeasOuter i : Measurable (fun x => ρ x * ∫⁻ Y, F i (x, Y) ∂κ x) :=
    hρ.mul ((hTF i).lintegral_kernel_prod_right' (κ := κ))
  change (⨆ i : ℕ, ∫⁻ x, ρ x * (∫⁻ Y, F i (x, Y) ∂κ x) ∂orderedLengthMeasure 1 L) = _
  rw [← lintegral_iSup hMeasOuter hMonOuter, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro x
  have hMonoInner : Monotone (fun i : ℕ => fun Y => F i (x, Y)) :=
    fun i i' hi Y => hMon i i' hi x Y
  have hMeasInner (i : ℕ) : Measurable (fun Y => F i (x, Y)) :=
    (hTF i).comp (measurable_const.prodMk measurable_id)
  have hInner :
      (∫⁻ Y, ⨆ i, F i (x, Y) ∂κ x) =
        if x.val 0 ∈ Icc d L then ENNReal.ofReal (localFiniteCapArea j) else 0 := by
    have hSup (Y : Marks) :
        (⨆ i, F i (x, Y)) =
          if x.val 0 ∈ Icc d L then ENNReal.ofReal (localFiniteCapArea j) else 0 :=
      original_screened_mark_profile_sup A hc W j hCap σ hMono hExhaust d L x Y
    rw [lintegral_congr hSup, lintegral_const]
    let : IsProbabilityMeasure (κ x) := original_cap_mark_measure_probability Jcap _
    rw [measure_univ, mul_one]
  rw [← ENNReal.mul_iSup, ← lintegral_iSup hMeasInner hMonoInner, hInner]
  by_cases hx : x.val 0 ∈ Icc d L
  · simp only [hx, ite_true, ρ]
    exact mul_comm _ _
  · simp only [hx, ite_false, mul_zero]

set_option maxHeartbeats 2600000 in
-- The two monotone limits retain the actual cap geometry and its measured cusp frame.
open scoped Classical in
include S in
/-- On the actual annealed infinite-area planar surface, the unscreened
fixed-type root expectation is exactly full cap area times (X.2) in
the original positive length interval. -/
theorem actual_limit_native_cap_expectation_eq_full_intensity
    [T2Space Marks] [LocallyCompactSpace Marks]
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (d L : ℝ) (hd : 0 < d) (hL : 0 ≤ L) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j d L Γ ∂η) =
      ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ x : PositiveLengths 1, if x.val 0 ∈ Icc d L then
          ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
          else 0 ∂orderedLengthMeasure 1 L := by
  let Jcap := S.joint 0 (j + 3) hCap Z
  obtain ⟨σ, hMono, hSets, hExhaust⟩ := total_fricke_exhaustion_of_locallyCompact_topology ref Z
  obtain ⟨m, b, hb⟩ := exists_actual_fricke_reference_generators R
  let accepts (i : ℕ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen ref Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p (i : ℝ)
  let N (i : ℕ) := nativeOpenCapRootCount (accepts i) j d L
  have hMeas (i : ℕ) : Measurable (N i) := by
    apply measurable_nativeOpenCapRootCount
    have hShape : MeasurableSet {p | groupInIntrinsicFrickeScreen ref Z (σ i) (waistSideGroup p)} :=
      (measurableSet_groupInIntrinsicFrickeScreen ref Z (σ i) b hb (hSets i).2).preimage
        measurable_waistSideGroup
    let depthCoordinates (p : WaistSideRoot) := ((waistSideGroup p, p.val.2),(i : ℝ))
    have hCoordinates : Measurable depthCoordinates :=
      (measurable_waistSideGroup.prodMk (measurable_snd.comp measurable_subtype_coe)).prodMk
        measurable_const
    have hDepth : MeasurableSet {p | waistSideDeepCusp p (i : ℝ)} :=
      measurableSet_groupDeepCusp.preimage hCoordinates
    exact hShape.inter hDepth.compl
  have hMon : Monotone N := by
    intro i k hik Γ
    exact nativeOpenCapRootCount_mono
      (fun p h => ⟨groupInIntrinsicFrickeScreen_mono ref Z (hMono hik) _ h.1,
        not_waistSideDeepCusp_mono (Nat.cast_le.mpr hik) _ h.2⟩) j d L Γ
  calc
    _ = ∫⁻ Γ, ⨆ i, N i Γ ∂η := by
      apply lintegral_congr_ae
      filter_upwards [hGeo] with Γ hΓ
      exact native_cap_root_count_eq_sup_compact_fricke_depth W hCap Γ
        (WP.V5.Stage1.CoherentLift.classicalLift Γ.val.group Γ.property.2) hΓ.1 hΓ.2
        σ hMono hExhaust d L
    _ = ⨆ i, ∫⁻ Γ, N i Γ ∂η := lintegral_iSup hMeas hMon
    _ = ⨆ i, originalCapMarkedIntegral Jcap L (localCapWaistDensity P G lam j)
        (originalScreenedCapMarkTest R (σ i) d L (i : ℝ)) := by
      congr 1
      funext i
      exact actual_limit_native_screened_expectation_eq_marked_integral A hc W S j hCap Jcap (σ i)
        C η (hSets i).1 (hSets i).2 lam hlam hA gs ns hs hpos hg hDensity
        d L i hd hL (Nat.cast_nonneg _)
    _ = _ := original_cap_marked_integral_sup_eq_full_area A hc W S j hCap Jcap σ hMono
      (fun i => (hSets i).2) hExhaust b hb lam hlam.le d L

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
