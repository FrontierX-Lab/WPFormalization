import Papers.WP.Proof.Local.DenseActual

/-! Equality almost everywhere on the actual marked sample. Measurable
covers of failure and of success give an invariant null test on each fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped UpperHalfPlane ENNReal MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.CuspOpening

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {Src : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices Src)
  {n : ℕ} (D : MulticurveCutData n 1) (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

private theorem exact_face_measurable (c : Fin D.components) :
    Measurable (fun x : PositiveLengths 1 => cutLengthFace D x c) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro i
  change Measurable (fun x : PositiveLengths 1 => D.boundaryLengths x.val c i)
  obtain ⟨j,rfl⟩ := (Fintype.equivFin (D.Boundary c)).surjective i
  cases j with
  | inl j =>
    simp only [MulticurveCutData.boundaryLengths,Equiv.symm_apply_apply]
    exact measurable_const
  | inr j =>
    simp only [MulticurveCutData.boundaryLengths,Equiv.symm_apply_apply]
    exact (measurable_pi_apply j.val.1).comp measurable_subtype_coe

private def exactKernel (c : Fin D.components) :
    ProbabilityTheory.Kernel (PositiveLengths 1) (PieceTotal Src D st c) :=
  (Slices.joint _ _ (st c) (zeroSlots D c)).precompose (fun x => cutLengthFace D x c)
    (exact_face_measurable D c)

private theorem exact_kernel_apply (c : Fin D.components) (x : PositiveLengths 1)
    (B : Set (PieceTotal Src D st c)) (hB : MeasurableSet B) :
    exactKernel Slices D st c x B =
      G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
        (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B) x) := by
  let L := cutLengthFace D x c
  let f := (Slices.typeSource _ _ (st c)).toOriginal L.val L.nonnegative
  let j := moduliSlice (pieceReference Src D st c) L
  have hj : Measurable j := measurable_moduliSlice _ _
  have hf : MeasurePreserving f _ _ :=
    (Slices.typeSource _ _ (st c)).measure_preserving L.val L.nonnegative
  let M := ((Slices.typeSource _ _ (st c)).family.measure L.val L.nonnegative)
  change Measure.map j M B = G.wpMeasure (D.genus c) (D.boundaryCount c) L.val
    ((j ∘ f.symm) ⁻¹' B)
  have he : f ⁻¹' ((j ∘ f.symm) ⁻¹' B) = j ⁻¹' B := by
    ext m
    change j (f.symm (f m)) ∈ B ↔ j m ∈ B
    rw [f.symm_apply_apply]
  rw [Measure.map_apply hj hB,← hf.map_eq,Measure.map_apply hf.measurable
    ((hj.comp f.symm.measurable) hB),he]

variable (T : MulticurveTopology.{u, v, w, z} G H) {g k : ℕ}

set_option maxHeartbeats 2400000 in
-- The measurable pullback goes through both moduli quotients and the marked cut.
/-- An invariant measurable test that covers every rejection and agrees with
the physical screen on almost every original slice. -/
theorem finite_opening_screen_with_error (hg : 1 ≤ g)
    (o : OriginalCapOrbit T (g := g) (n := n) (k := k)) (L : ℝ) (a E : ℝ≥0∞) :
    let D := T.cut o.val
    let st := T.cut_stable o.val
    let c := originalCapOrbitChild T o
    ∃ F J : ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      Measurable (badCutChildTest Slices D st c F) ∧
      InvariantObservable Src Slices D st (badCutChildTest Slices D st c F) ∧
      (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ F x) ∧
      (∀ x, F x \ physicalBadOpeningFibre Slices D st c x a E ⊆ J x) ∧
      Measurable (badCutChildTest Slices D st c J) ∧
      InvariantObservable Src Slices D st (badCutChildTest Slices D st c J) ∧
      (∀ᵐ x ∂positiveWaistWindowMeasure L,
        G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c) (J x) = 0) := by
  classical
  intro D st c
  let P := pieceReference Src D st c
  let Z := zeroSlots D c
  let K := exactKernel Slices D st c
  have hK (x : PositiveLengths 1) : K x univ ≠ ⊤ := by
    change exactKernel Slices D st c x univ ≠ ⊤
    rw [exact_kernel_apply Slices D st c x _ MeasurableSet.univ]
    exact ne_top_of_le_ne_top
      (G.finite_volume _ _ _ (st c) (cutLengthFace D x c).nonnegative)
      (measure_mono (subset_univ _))
  let := WP.V5.Stage1.TwoRootWeighted.positive_measure_sigmaFinite 1
  let ν := positiveWaistWindowMeasure L
  let : SFinite ν := by unfold ν positiveWaistWindowMeasure; infer_instance
  obtain ⟨η, hην, hη⟩ := finite_base_for_finite_slices ν K hK
  let μ := η.bind K
  let bad : Set (PieceTotal Src D st c) := {y | ¬totalModuliHasOpeningCutoff P Z a E y}
  obtain ⟨U, hU, hSub, hAE, _⟩ :=
    total_opening_cutoff_borel_rejection_finite P Z UpperHalfPlane.I a E μ
  let B := openingInvariantRejection P Z U
  have hIncl : bad ⊆ B := physical_bad_subset_opening_invariant_rejection P Z a E U hSub
  have hEq : B =ᵐ[μ] bad := by
    filter_upwards [hAE.mem_iff] with x hx
    exact propext ⟨fun h => hx.mp (opening_invariant_rejection_subset P Z U h),
      fun h => hIncl h⟩
  let F := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' B)
  have hB := measurableSet_opening_invariant_rejection P Z U hU
  have hSound (x : PositiveLengths 1) :
      physicalBadOpeningFibre Slices D st c x a E ⊆ F x := by
    intro Y hY
    apply hIncl
    exact (total_moduli_opening_cutoff_slice P Z _ _ _).not.mpr hY
  let V := toMeasurable μ badᶜ
  have hV : MeasurableSet V := measurableSet_toMeasurable _ _
  have hv : V =ᵐ[μ] badᶜ :=
    NullMeasurableSet.toMeasurable_ae_eq ⟨Bᶜ, hB.compl, hEq.compl.symm⟩
  let C := openingInvariantRejection P Z V
  have hc : badᶜ ⊆ C := by
    intro x hx
    apply mem_iInter.mpr
    intro s
    change (if h : ∃ b, PhysicalPeripheralSigns P b s then
      moduliPeripheralPrecompose P Z h.choose s h.choose_spec else id) x ∈ V
    apply subset_toMeasurable μ badᶜ
    split
    · rename_i h
      intro hbad
      exact hx ((total_moduli_opening_cutoff_precompose P Z h.choose_spec x a E).not.mp hbad)
    · exact hx
  have hC : C =ᵐ[μ] badᶜ := by
    filter_upwards [hv.mem_iff] with x hx
    exact propext ⟨fun h => hx.mp (opening_invariant_rejection_subset P Z V h), fun h => hc h⟩
  let N := B ∩ C
  have hN : MeasurableSet N := hB.inter (measurableSet_opening_invariant_rejection P Z V hV)
  have hae : N =ᵐ[μ] (∅ : Set (PieceTotal Src D st c)) := by
    simpa only [inter_compl_self] using hEq.inter hC
  have hz : μ N = 0 := by simpa only [sdiff_empty] using (ae_eq_set.mp hae).1
  let J := cutChildJointFibre Slices D st c (Prod.snd ⁻¹' N)
  have hInvariance (U : Set (PieceTotal Src D st c))
      (hU : ∀ (x : TotalModuli P Z) (s : Fin (D.boundaryCount c) → Bool)
        (b : MulAut (Deck _))
        (hb : PhysicalPeripheralSigns P b s), moduliPeripheralPrecompose P Z b s hb x ∈ U ↔ x ∈ U) :
      InvariantObservable Src Slices D st
        (badCutChildTest Slices D st c (cutChildJointFibre Slices D st c (Prod.snd ⁻¹' U))) := by
    apply original_cap_cut_joint_fibre_invariant T o Slices hg
    intro x ρ σ q hG hP
    obtain ⟨s,b,hb,hEq⟩ := moduli_slice_equal_after_physical_peripheral_precompose P Z
      (L:=cutLengthFace D x c) ρ σ q hG hP
    change (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli ρ)) ∈ U ↔
      (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli σ)) ∈ U
    rw [←hEq]
    exact hU _ s b hb
  refine ⟨F, J, measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hB),
    hInvariance B (mem_opening_invariant_rejection_precompose P Z U), hSound, ?_,
    measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hN), hInvariance N ?_, ?_⟩
  · rintro x Y ⟨hY, hTrue⟩
    exact ⟨hY, hc (fun hFail =>
      hTrue ((total_moduli_opening_cutoff_slice P Z _ _ _).not.mp hFail))⟩
  · intro x s b hb
    exact and_congr (mem_opening_invariant_rejection_precompose P Z U x s b hb)
      (mem_opening_invariant_rejection_precompose P Z V x s b hb)
  · have hi : ∫⁻ x : PositiveLengths 1, K x N ∂η = 0 := by
      rw [← Measure.bind_apply hN K.measurable.aemeasurable]
      exact hz
    have hn := (lintegral_eq_zero_iff' (K.measurable_coe hN).aemeasurable).mp hi
    filter_upwards [hn.filter_mono hην.ae_le] with x hx
    exact (exact_kernel_apply Slices D st c x N hN).symm.trans hx

end WP.V5.DenseCapCount
end

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Topology BigOperators
universe u v w z
namespace WP.V5.DenseCapCount
open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.Probability
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.PointPrefix
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording WP.V5.EndpointWaists
open WP.V5.DenseGeometry WP.V5.DenseShifts WP.V5.DenseScales
open WP.V5.CuspOpening WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Spectral.PlanarCutoffs

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (hG : SourceGraphCertificates W)
  (readout : P2SpectrumReadout W hG) (Slices : ClassicalBorderedSlices W)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)
  (Col : CollarGeometry G H T) (n : ℕ → ℕ)
  (β : ∀ g, ∀ X : G.Moduli g (n g) (fun _ => 0), Fin (n g) ≃
    ParabolicCuspClass (chosenSourceLift (A.model g (n g) X).surface).group)

local notation "M" g:max => G.Moduli g (n g) (fun _ => 0)
local notation "μ" g:max => wpProbability G g (n g)
local notation "C" g:max X:max R:max => NativeScoreCapCandidates A hc T (β g) X R (Icc 1 2)

set_option maxHeartbeats 2600000 in
-- Combine uniform physical budgets with the marked count on the same cut.
include MI in
/-- On the subcubic band, only the resistance and quadratic defects
contribute to the rejected count. -/
theorem subcubic_physical_mean
    (hn : DenseGrowth n) (hCollapse : CollapseWindow n)
    (hsub : Tendsto (fun g => (n g : ℝ) / (g : ℝ) ^ 3) atTop (𝓝 0))
    (hLabels : ∀ g (hs : WP.Stable g (n g)), SourceLabelsAgree A hc (β g) W hs)
    (R b Cₐ Cₑ Cₙ : ℝ) (hR : 0 < R) (hN : 0 ≤ Cₙ)
    {ε U : ℝ} (hε : 0 < ε) (hU : 0 < U)
    (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U) :
    ∀ᶠ g in atTop,
      let K := (denseCollapseCutoffs P g (n g)).1
      let L₀ := 2 * R * (denseCollapseCutoffs P g (n g)).2.1
      let H₀ := (denseCollapseCutoffs P g (n g)).2.2
      let Y := H₀ + 2 + b⁻¹
      let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L₀))
      let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L₀ ^ 2 * Y))
      let I := ↥(capScoreMarkIndices g (n g) (Icc (1 : ℝ) 2))
      let L := fun j : I => capScoreRadius P g (n g) (j.val + 2) R
      let O := fun j : I => OriginalCapOrbit T (g := g) (n := n g) (k := j.val + 2)
      ∃ F : ∀ j : I, ∀ o : O j, OriginalCapChildFamily T (hc := hc) (L j) (β g) o,
        (∀ j o, PointwiseReindexedFamily A hc (β g) (T.cut o.val) (L j)
          W Slices (T.cut_stable o.val) (F j o)) ∧
        let B := fun X : M g =>
          ∑ j : I, ((nativeRejectedCapCandidates A hc T (β g) (L j) X (j.val + 2)
            (F j) (fun o x => physicalBadOpeningFibre Slices (T.cut o.val) (T.cut_stable o.val)
              (originalCapOrbitChild T o) x a e)).card : ℝ≥0∞)
        let bound := ENNReal.ofReal (4 * R ^ 2 * (Cₙ * (K ^ (-1 / 6 : ℝ) * Real.log K)) +
          (R ^ 4 / 4) *
          (denseQ g (n g) * areaMoment P 4 (WP.RandomGeometry.primitiveSaddleX g (n g)) /
            denseS P g (n g) ^ 4))
        AEMeasurable B (μ g) ∧
          (∫⁻ X, B X ∂(μ g)) ≤ bound ∧ (μ g) {X | 1 ≤ B X} ≤ bound := by
  classical
  obtain ⟨hKtop, _, _, hHtop, hLY⟩ := subcubic_collapse_cutoff_scales P n hn hCollapse hsub b
  have hWaist := hLY.const_mul (2*R)
  simp only [mul_zero] at hWaist
  filter_upwards [exists_original_marked_bad_window_mean_bound_ae Slices T MI n hn hsub
    R hR.le β hLabels, hKtop.eventually_ge_atTop (max 3 (U^2)),
    hHtop.eventually_ge_atTop 0, hWaist.eventually_lt_const hε, eventually_ge_atTop (2:ℕ),
    (dense_cusps_tendsto n hn).eventually_ge_atTop 2] with g hBound hKscale hH hSmall hg hn₂
  dsimp only at hBound ⊢
  obtain ⟨F, hF, hMean⟩ := hBound
  let K := (denseCollapseCutoffs P g (n g)).1
  let L₀ := 2*R*(denseCollapseCutoffs P g (n g)).2.1
  let H₀ := (denseCollapseCutoffs P g (n g)).2.2
  let Y := H₀+2+b⁻¹
  let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L₀))
  let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L₀^2*Y))
  let I := ↥(capScoreMarkIndices g (n g) (Icc (1:ℝ) 2))
  let L := fun j : I => capScoreRadius P g (n g) (j.val+2) R
  let O := fun j : I => OriginalCapOrbit T (g:=g) (n:=n g) (k:=j.val+2)
  let p := Cₙ*(K^(-1/6:ℝ)*Real.log K)
  have hK : 3 ≤ K := (le_max_left _ _).trans hKscale
  have hp : 0 ≤ p := mul_nonneg hN (mul_nonneg (Real.rpow_nonneg (by linarith only [hK]) _)
    (Real.log_nonneg (by linarith only [hK])))
  have hu : U ≤ Real.sqrt K := by
    apply (sq_le_sq₀ hU.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by linarith only [hK])]
    exact (le_max_right _ _).trans hKscale
  have hSmall' : L₀*Y ≤ ε := by
    change (2*R*(denseCollapseCutoffs P g (n g)).2.1)*Y ≤ ε
    rw [mul_assoc]
    exact hSmall.le
  choose E N hMeas hInv hSub hGap hMeasN hInvN hNull using fun (j : I) (o : O j) =>
    finite_opening_screen_with_error Slices T (by omega : 1 ≤ g) o (L j) a e
  refine ⟨F, hF, ?_⟩
  have hCount := hMean E p hp hMeas hInv (fun j o => by
    filter_upwards [hNull j o, ae_restrict_mem (measurableSet_positiveWaistWindow (L j))]
      with x hzero hx
    intro _
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    have heq : E j o x =ᵐ[
        G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)]
        physicalBadOpeningFibre Slices D (T.cut_stable o.val) c x a e := by
      apply ae_eq_set.mpr
      exact ⟨measure_mono_null (hGap j o x) hzero, by
        rw [sdiff_eq_empty.mpr (hSub j o x), measure_empty]⟩
    rw [measure_congr heq]
    have hIndex : j.val ∈ capScoreMarkIndices g (n g) (Icc (1:ℝ) 2) := j.property
    unfold capScoreMarkIndices at hIndex
    simp only [Finset.mem_filter] at hIndex
    have hm : capMark g (n g) (j.val+2) ∈ Icc (1:ℝ) 2 := hIndex.2
    obtain ⟨hLeft, hRight⟩ := subcubic_cap_size_band P (by omega : 1 ≤ g) hn₂ hm
    change K ≤ ((j.val+2:ℕ):ℝ)-1 at hLeft
    change ((j.val+2:ℕ):ℝ)-1 ≤ 2*K at hRight
    have hN' : 2 ≤ j.val+1 := by
      by_contra! hs
      have hj : j.val = 0 := by omega
      rw [hj] at hLeft
      norm_num at hLeft
      linarith only [hK, hLeft]
    have hSize : ((j.val+1+2:ℕ):ℝ) = ((j.val+2:ℕ):ℝ)+1 := by push_cast; ring
    have hL : L j ≤ L₀ := by
      have hd := (dense_parameters_positive P g (n g) (by omega : 1 ≤ g) hn₂).2.2.2.2
      change R*(((j.val+2:ℕ):ℝ)-1)/denseS P g (n g) ≤ L₀
      calc
        _ ≤ R*(2*K)/denseS P g (n g) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRight hR.le) hd.le
        _ = _ := by
          change R*(2*K)/denseS P g (n g) = 2*R*(K/denseS P g (n g))
          ring
    have hResult := selected_opening_estimate Slices T hN hLocal hN' o x hK
      (by linarith only [hSize, hLeft]) (by linarith only [hSize, hRight]) hu hH
      ((hx 0).trans hL) hSmall'
    refine hResult.trans (ENNReal.ofReal_le_ofReal ?_)
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      ((sq_le_sq₀ (x.property 0).le ((x.property 0).le.trans (hx 0))).mpr (hx 0)) (by norm_num)))
  simp_rw [original_marked_bad_count_eq_native_rejects A hc T (β g) _ _ Slices] at hCount
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  have hAE := original_native_marked_bad_count_ae_eq A hc T (β g) Slices
    (fun j : I => j.val+2) L hg hn₂ hs (hLabels g hs) F _ E N hF
    hSub hGap hMeasN hInvN hNull
  refine ⟨hCount.1.aemeasurable.congr hAE.symm, (lintegral_congr_ae hAE).trans_le hCount.2, ?_⟩
  have hMarkov := meas_ge_le_lintegral_div («μ» := wpProbability G g (n g))
    hCount.1.aemeasurable (by norm_num : (1:ℝ≥0∞) ≠ 0) (by norm_num : (1:ℝ≥0∞) ≠ ⊤)
  rw [div_one] at hMarkov
  refine (measure_congr ?_).trans_le (hMarkov.trans hCount.2)
  filter_upwards [hAE] with X hX
  exact congrArg (fun s : ℝ≥0∞ => 1 ≤ s) hX

end WP.V5.DenseCapCount
end
