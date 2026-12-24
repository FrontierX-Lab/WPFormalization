import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningFiniteTrial
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OriginalJointOpeningScreen
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCanonicalFibre
import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Measure
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NativeDenseCollapseMain

/-! The positive cut is measured against the original waist law. To use finite-measure
analytic regularity, weight that law by the inverse fibre mass, then transfer the
null exceptional set back by absolute continuity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WP.V5.DenseCapCount

/-- A finite equivalent base can be weighted further until the mixture of the
finite slices is finite. Every original almost-everywhere implication then
follows by absolute continuity. -/
theorem finite_base_for_finite_slices {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure X) [SFinite ν] (K : Kernel X Y) (hK : ∀ x, K x univ ≠ ⊤) :
    ∃ η : Measure X, ν ≪ η ∧ IsFiniteMeasure (η.bind K) := by
  obtain ⟨μ, hf, hμ, _⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  let f (x : X) := (K x univ)⁻¹
  have hm : Measurable f := (K.measurable_coe MeasurableSet.univ).inv
  refine ⟨μ.withDensity f, hμ.trans ?_, ⟨?_⟩⟩
  · intro s hs
    have h : {x | f x ≠ 0} = univ :=
      eq_univ_of_forall fun x => ENNReal.inv_ne_zero.mpr (hK x)
    simpa only [h, univ_inter] using (withDensity_apply_eq_zero hm).mp hs
  · rw [Measure.bind_apply MeasurableSet.univ K.measurable.aemeasurable,
      lintegral_withDensity_eq_lintegral_mul μ hm (K.measurable_coe MeasurableSet.univ)]
    calc
      _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => ENNReal.inv_mul_le_one _
      _ < ⊤ := by simp

end WP.V5.DenseCapCount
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

private theorem waist_face_measurable (c : Fin D.components) :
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

private def waistKernel (c : Fin D.components) :
    ProbabilityTheory.Kernel (PositiveLengths 1) (PieceTotal Src D st c) :=
  (Slices.joint _ _ (st c) (zeroSlots D c)).precompose (fun x => cutLengthFace D x c)
    (waist_face_measurable D c)

private theorem waist_kernel_apply (c : Fin D.components) (x : PositiveLengths 1)
    (B : Set (PieceTotal Src D st c)) (hB : MeasurableSet B) :
    waistKernel Slices D st c x B =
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
theorem finite_opening_screen (hg : 1 ≤ g)
    (o : OriginalCapOrbit T (g := g) (n := n) (k := k)) (L : ℝ) (a E : ℝ≥0∞) :
    let D := T.cut o.val
    let st := T.cut_stable o.val
    let c := originalCapOrbitChild T o
    ∃ F : ∀ x : PositiveLengths 1, Set (OriginalCapFibre T o x),
      Measurable (badCutChildTest Slices D st c F) ∧
      InvariantObservable Src Slices D st (badCutChildTest Slices D st c F) ∧
      (∀ x, physicalBadOpeningFibre Slices D st c x a E ⊆ F x) ∧
      (∀ᵐ x ∂positiveWaistWindowMeasure L,
        F x =ᵐ[G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)]
          physicalBadOpeningFibre Slices D st c x a E) := by
  intro D st c
  let P := pieceReference Src D st c
  let Z := zeroSlots D c
  let K := waistKernel Slices D st c
  have hK (x : PositiveLengths 1) : K x univ ≠ ⊤ := by
    change waistKernel Slices D st c x univ ≠ ⊤
    rw [waist_kernel_apply Slices D st c x _ MeasurableSet.univ]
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
  refine ⟨F, measurable_cut_child_joint_bad_test _ _ _ _ _ (measurable_snd hB), ?_, hSound, ?_⟩
  · apply original_cap_cut_joint_fibre_invariant T o Slices hg
    intro x ρ σ q hG hP
    obtain ⟨s, b, hb, hEq⟩ := moduli_slice_equal_after_physical_peripheral_precompose P Z
      (L:=cutLengthFace D x c) ρ σ q hG hP
    change (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli ρ)) ∈ B ↔
      (moduliSlice P (cutLengthFace D x c) (BorderedWP.toModuli σ)) ∈ B
    rw [← hEq]
    exact mem_opening_invariant_rejection_precompose P Z U _ s b hb
  · let N := toMeasurable μ (B \ bad)
    have hN : MeasurableSet N := measurableSet_toMeasurable _ _
    have hz : μ N = 0 := (measure_toMeasurable _).trans (ae_eq_set.mp hEq).1
    have hi : ∫⁻ x : PositiveLengths 1, K x N ∂η = 0 := by
      rw [← Measure.bind_apply hN K.measurable.aemeasurable]
      exact hz
    have hn := (lintegral_eq_zero_iff' (K.measurable_coe hN).aemeasurable).mp hi
    filter_upwards [hn.filter_mono hην.ae_le] with x hx
    apply ae_eq_set.mpr
    refine ⟨measure_mono_null ?_
      ((waist_kernel_apply Slices D st c x N hN).symm.trans hx), ?_⟩
    · rintro Y ⟨hY, hTrue⟩
      apply subset_toMeasurable μ (B \ bad)
      refine ⟨hY, ?_⟩
      intro hFail
      exact hTrue ((total_moduli_opening_cutoff_slice P Z _ _ _).not.mp hFail)
    · rw [sdiff_eq_empty.mpr (hSound x), measure_empty]

open WP.External.ShortFillingGeometry WP.V5.Local.BorderedWP WP.V5.DenseGeometry
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry WP.V5.Spectral.PlanarCutoffs

/-- The one positive boundary comparison used by both finite-ratio bands.
Here the boundary length is x. The quadratic defect uses that actual length. -/
def CanonicalOpeningEstimate (ε b Cₐ Cₑ Cₙ U : ℝ) : Prop :=
  ∀ (N : ℕ) (_hN : 2 ≤ N) (K L H₀ x : ℝ),
    3 ≤ K → K ≤ ((N+2:ℕ):ℝ) → ((N+2:ℕ):ℝ) ≤ 2*K+2 → U ≤ Real.sqrt K →
    0 ≤ H₀ → ∀ hx : 0 < x, x ≤ L → L*(H₀+2+b⁻¹) ≤ ε →
    let μ := G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) x)
    let a := ENNReal.ofReal (Cₐ*(Real.sqrt K+L))
    let e := ENNReal.ofReal (Cₑ*((Real.log K)⁻¹+L^2*(H₀+2+b⁻¹)))
    μ {Y | ¬ originalSliceHasOpeningCutoff Slices 0 (N+2) (by unfold WP.Stable; omega)
        (oneBoundaryLengths (N+2) x) (oneBoundaryLengths_nonneg _ _ hx.le) a e Y} ≤
      ENNReal.ofReal (Cₙ * resistanceFailureRate (Real.sqrt ((N+2:ℕ):ℝ)) + x^2/16) * μ univ

set_option maxHeartbeats 1600000 in
-- Pull back the exact rejection through the dependent labelled fibre equivalence.
/-- Normalized failure on the actual selected child, with the observed waist length. -/
theorem selected_opening_estimate {ε b Cₐ Cₑ Cₙ U : ℝ}
    (hN₀ : 0 ≤ Cₙ) (hLocal : CanonicalOpeningEstimate Slices ε b Cₐ Cₑ Cₙ U)
    {N : ℕ} (hN : 2 ≤ N) (o : OriginalCapOrbit T (g := g) (n := n) (k := N + 1))
    (x : PositiveLengths 1) {K L H₀ : ℝ}
    (hK : 3 ≤ K) (hL : K ≤ ((N + 2 : ℕ) : ℝ)) (hR : ((N + 2 : ℕ) : ℝ) ≤ 2 * K + 2)
    (hU : U ≤ Real.sqrt K) (hH : 0 ≤ H₀) (hx : x.val 0 ≤ L)
    (hε : L * (H₀ + 2 + b⁻¹) ≤ ε) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    let a := ENNReal.ofReal (Cₐ * (Real.sqrt K + L))
    let e := ENNReal.ofReal (Cₑ * ((Real.log K)⁻¹ + L ^ 2 * (H₀ + 2 + b⁻¹)))
    let μ := G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
    (μ univ)⁻¹ * μ (physicalBadOpeningFibre Slices D (T.cut_stable o.val) c x a e) ≤
      ENNReal.ofReal (Cₙ * (K ^ (-1 / 6 : ℝ) * Real.log K) + (x.val 0) ^ 2 / 16) := by
  intro D c a e μ
  obtain ⟨f, hf, he⟩ := original_cap_fibre_canonical_opening_relabel Slices T hN o x
  let B := physicalBadOpeningFibre Slices D (T.cut_stable o.val) c x a e
  have hB : f ⁻¹' B =
      {Y | ¬ originalSliceHasOpeningCutoff Slices 0 (N+2) (by unfold WP.Stable; omega)
        (oneBoundaryLengths (N+2) (x.val 0))
        (oneBoundaryLengths_nonneg _ _ (x.property 0).le) a e Y} :=
    Set.ext fun Y => he Y a e
  have hRate : resistanceFailureRate (Real.sqrt ((N+2:ℕ):ℝ)) ≤
      K^(-1/6:ℝ) * Real.log K := by
    have heq : ((N+2:ℕ):ℝ) = ((N+1:ℕ):ℝ) + 1 := by push_cast; ring
    rw [heq] at hL hR ⊢
    exact (resistance_budgets_on_real_band K (N+1) hK hL hR).2.2.1
  have h₀ := hLocal N hN K L H₀ (x.val 0) hK hL hR hU hH (x.property 0) hx hε
  let p := ENNReal.ofReal (Cₙ*(K^(-1/6:ℝ)*Real.log K)+(x.val 0)^2/16)
  have hBase : μ B ≤ p * μ univ := by
    dsimp only [μ]
    rw [← hf.map_eq, f.map_apply B, hB, f.map_apply univ, preimage_univ]
    exact h₀.trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul_of_nonneg_left hRate hN₀) le_rfl)) _)
  refine (mul_le_mul_right hBase _).trans ?_
  rw [← mul_assoc, mul_comm _ p, mul_assoc]
  exact (mul_le_mul_right (ENNReal.inv_mul_le_one _) _).trans_eq (mul_one p)

end WP.V5.DenseCapCount
end
