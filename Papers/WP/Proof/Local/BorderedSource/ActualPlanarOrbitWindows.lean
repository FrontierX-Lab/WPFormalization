import Papers.WP.Proof.Local.BorderedSource.ReferencePositivePlanarOrbitMeasure
import Papers.WP.Proof.Local.BorderedSource.ReferenceOrbitTotal
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial

/-! The original planar orbit identity at a fixed inherited cuff.
The orbit counting function is Borel on the actual fixed slice.
Strict length windows determine the full unnormalized integral. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN WP.V5.Local.CutTree WP.V5.Local.CuspLabels WP.V5.Local.WPSource
open WP.V5.Spectral (carrierBoundaryLengths)
open WP.RandomGeometry (activeBoundaryLengths)
open WP.V5.Stage1.PruningAttachment
open WP.V5.Stage1.RegularizedHeat.HeatExpectation

universe u v w

section
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (M : GeometricMarkingGroup P) (b : Deck R.val)

/-- Every nonnegative Borel weight gives a Borel count at the prescribed
boundary vector. This statement does not require an unfolding formula. -/
theorem referenceOrbitLengthTest_measurable_fixed (hL : ∀ i, 0 ≤ L i)
    (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    Measurable (referenceOrbitLengthTest (L := L) M b F) := by
  let Z := {i | L i = 0}
  let l : LengthFace n Z := ⟨L, fun i => ⟨fun h => h, fun h => lt_of_le_of_ne
    (hL i) (Ne.symm h)⟩⟩
  have h := (measurable_totalReferenceOrbitLengthTest (Z := Z) M b F hF).comp
    (measurable_moduliSlice P l)
  simpa only [Function.comp_def, totalReferenceOrbitLengthTest_moduliSlice] using h

private theorem orbit_intensity_fixed (hL : ∀ i, 0 ≤ L i) (μ : Measure (BorderedWP.Moduli P L)) :
    ∃ ν : Measure ℝ, ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      (∫⁻ X, referenceOrbitLengthTest M b F X ∂μ) = ∫⁻ t, F t ∂ν := by
  have hatom (X : BorderedWP.Moduli P L) :
      ∃ ν : Measure ℝ, ∀ (F : ℝ → ℝ≥0∞), Measurable F →
        referenceOrbitLengthTest M b F X = ∫⁻ t, F t ∂ν := by
    induction X using Quot.ind with
    | _ ρ =>
      refine ⟨Measure.sum (fun w : ReferenceWordOrbit M b =>
        Measure.dirac (referenceWordLength ρ w.val)), ?_⟩
      intro F hF
      rw [lintegral_sum_measure]
      change (∑' w : ReferenceWordOrbit M b, F (referenceWordLength ρ w.val)) = _
      simp only [lintegral_dirac]
  choose a ha using hatom
  have hm : Measurable a := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have h := referenceOrbitLengthTest_measurable_fixed M b hL (s.indicator 1)
      (measurable_const.indicator hs)
    have he (X : BorderedWP.Moduli P L) :
        referenceOrbitLengthTest M b (s.indicator 1) X = a X s := by
      rw [ha X (s.indicator 1) (measurable_const.indicator hs), lintegral_indicator_one hs]
    exact (funext he : referenceOrbitLengthTest (L := L) M b (s.indicator 1) =
      (fun X => a X s)) ▸ h
  refine ⟨μ.bind a, fun F hF => ?_⟩
  rw [Measure.lintegral_bind hm.aemeasurable hF.aemeasurable]
  exact lintegral_congr (fun X => ha X F hF)

end

private theorem strict_windows_determine_positive_integral
    (ν : Measure ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (h : ∀ q : ℚ, ν (Iio (q : ℝ)) =
      ∫⁻ t in Iio (q : ℝ), ENNReal.ofReal (g t) ∂volume.restrict (Ioi 0)) :
    ∀ (F : ℝ → ℝ≥0∞), Measurable F →
      (∫⁻ t, F t ∂ν) = ∫⁻ t in Ioi (0 : ℝ), F t * ENNReal.ofReal (g t) := by
  let μ := (volume.restrict (Ioi (0 : ℝ))).withDensity (fun t => ENNReal.ofReal (g t))
  have hw (q : ℚ) : μ (Iio (q : ℝ)) = ν (Iio (q : ℝ)) := by
    rw [h q]
    exact withDensity_apply _ measurableSet_Iio
  have he : μ = ν := by
    apply Measure.ext_of_generateFrom_of_iUnion (⋃ a : ℚ, {Iio (a : ℝ)})
      (fun n : ℕ => Iio ((n : ℚ) : ℝ)) Real.borel_eq_generateFrom_Iio_rat
      Real.isPiSystem_Iio_rat
    · apply eq_univ_of_forall
      intro x
      obtain ⟨n,hn⟩ := exists_nat_gt x
      exact mem_iUnion.mpr ⟨n, mem_Iio.mpr (by exact_mod_cast hn)⟩
    · intro n
      exact mem_iUnion.mpr ⟨(n : ℚ), rfl⟩
    · intro n
      rw [hw n, h, Measure.restrict_restrict measurableSet_Iio]
      have hsub : Iio ((n : ℚ) : ℝ) ∩ Ioi (0 : ℝ) ⊆ Icc (0 : ℝ) ((n : ℚ) : ℝ) :=
        fun _ hx => ⟨hx.2.le, hx.1.le⟩
      have hi : IntegrableOn g (Icc (0 : ℝ) ((n : ℚ) : ℝ)) :=
        hg.continuousOn.integrableOn_Icc
      exact ((lintegral_ofReal_le_lintegral_enorm _).trans_lt (hi.mono_set hsub).2).ne
    · intro s hs
      obtain ⟨q,hq⟩ := mem_iUnion.mp hs
      rw [show s = Iio (q : ℝ) from hq]
      exact hw q
  intro F hF
  rw [← he, lintegral_withDensity_eq_lintegral_mul _ hg.measurable.ennreal_ofReal hF]
  exact lintegral_congr (fun t => mul_comm _ _)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B₀ : SourceBundle A hc}
  {a l : ℕ} {hs : WP.Stable 0 (a + l + 1)}
  {S : ClassicalWPTypeSource B₀ 0 (a + l + 1) hs}
  (D : ClassicalBorderedTypeSource S)

/-- On the original fixed WP slice it suffices, and is necessary, to
unfold the unweighted strict counts at rational thresholds. No shrinking
of the range of external lengths or change of normalization is involved. -/
theorem fixed_planar_orbit_integration_iff_rational_counts :
    ClassicalFixedPositivePlanarOrbitIntegration D ↔
    (1 ≤ a → 2 ≤ l →
    ∀ (L : ℝ) (hL : 0 < L) (b : PSLAxis S.reference.val)
      (I : Finset (Fin (a + l))), I.card = l → HasPositivePlanarReferenceSplit (S:=S) L hL b I →
    ∀ q : ℚ,
      let x : Fin 1 → ℝ := fun _ => L
      let L₀ := carrierBoundaryLengths (a + l) x
      let h₀ := carrier_lengths_nonnegative (a + l) x (fun _ => hL)
      let W := referenceOrbitLengthTest (L:=L₀) S.markingGroup b.deck
        (fun t => if t < (q : ℝ) then 1 else 0)
      (∫⁻ X, W X ∂D.family.measure L₀ h₀) =
        ∫⁻ t in Ioo (0:ℝ) (q : ℝ), ENNReal.ofReal (
          wpVolume G 0 (a + 2) (activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L, t]) *
          wpVolume G 0 (l + 1) (activeBoundaryLengths (show 1 ≤ l + 1 by omega)
            (fun _ : Fin 1 => t)) * t)) := by
  let B (L t : ℝ) := wpVolume G 0 (a + 2)
    (activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L, t]) *
      wpVolume G 0 (l + 1)
        (activeBoundaryLengths (show 1 ≤ l + 1 by omega) (fun _ : Fin 1 => t)) * t
  have win (q : ℚ) : (fun t : ℝ => if t < (q:ℝ) then (1:ℝ≥0∞) else 0) =
      (Iio (q : ℝ)).indicator 1 := by
    ext t
    simp [Set.indicator_apply]
  have hint (q : ℚ) (L : ℝ) :
      (∫⁻ t in Ioi (0:ℝ), (Iio (q:ℝ)).indicator 1 t * ENNReal.ofReal (B L t)) =
        ∫⁻ t in Ioo (0:ℝ) (q : ℝ), ENNReal.ofReal (B L t) := by
    have h (t : ℝ) : (Iio (q:ℝ)).indicator 1 t * ENNReal.ofReal (B L t) =
        (Iio (q:ℝ)).indicator (fun t => ENNReal.ofReal (B L t)) t := by
      by_cases ht : t ∈ Iio (q:ℝ) <;> simp [ht]
    simp_rw [h]
    rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  constructor
  · intro U ha hl L hL b I hI hS q
    dsimp only
    rw [win q]
    exact (U ha hl L hL b I hI hS _ (measurable_const.indicator measurableSet_Iio)).2.trans
      (hint q L)
  intro U ha hl L hL b I hI hS F hF
  let L₀ := carrierBoundaryLengths (a + l) (fun _ : Fin 1 => L)
  have h₀ := carrier_lengths_nonnegative (a + l) (fun _ : Fin 1 => L) (fun _ => hL)
  let μ := D.family.measure L₀ h₀
  refine ⟨referenceOrbitLengthTest_measurable_fixed S.markingGroup b.deck h₀ F hF, ?_⟩
  obtain ⟨ν,hν⟩ := orbit_intensity_fixed S.markingGroup b.deck h₀ μ
  let A₁ (t : ℝ) := activeBoundaryLengths (show 2 ≤ a + 2 by omega) ![L, t]
  let A₂ (t : ℝ) := activeBoundaryLengths (show 1 ≤ l + 1 by omega) (fun _ : Fin 1 => t)
  let g (t : ℝ) := actualBoundaryVolumePolynomial G 0 (a + 2) (A₁ t) *
    actualBoundaryVolumePolynomial G 0 (l + 1) (A₂ t) * t
  have hg : Continuous g := by
    have h₁ : Continuous A₁ := by
      apply continuous_pi
      intro i
      apply continuous_finsetSum
      intro j _
      by_cases he : Fin.castLE (show 2 ≤ a + 2 by omega) j = i
      · simp only [ite_eq_left he]
        fin_cases j
        · exact continuous_const
        · exact continuous_id
      · simp only [ite_eq_right he]
        exact continuous_const
    have h₂ : Continuous A₂ := by
      apply continuous_pi
      intro i
      apply continuous_finsetSum
      intro j _
      by_cases he : Fin.castLE (show 1 ≤ l + 1 by omega) j = i
      · simp only [ite_eq_left he]
        exact continuous_id
      · simp only [ite_eq_right he]
        exact continuous_const
    exact (((actualBoundaryVolumePolynomial_continuous G 0 _).comp h₁).mul
      ((actualBoundaryVolumePolynomial_continuous G 0 _).comp h₂)).mul continuous_id
  have eq (t : ℝ) (ht : 0 < t) : B L t = g t := by
    have h₁ : ∀ i, 0 ≤ A₁ t i := by
      apply WP.RandomGeometry.activeBoundaryLengths_nonneg
      intro j
      fin_cases j
      · exact hL.le
      · exact ht.le
    have h₂ : ∀ i, 0 ≤ A₂ t i :=
      WP.RandomGeometry.activeBoundaryLengths_nonneg _ _ (fun _ => ht.le)
    dsimp only [B,g]
    rw [wpVolume_eq_actualBoundaryVolumePolynomial G 0 (a + 2) (by unfold Stable; omega) _ h₁,
      wpVolume_eq_actualBoundaryVolumePolynomial G 0 (l + 1) (by unfold Stable; omega) _ h₂]
  have hcq (q : ℚ) : ν (Iio (q : ℝ)) =
      ∫⁻ t in Iio (q : ℝ), ENNReal.ofReal (g t) ∂volume.restrict (Ioi 0) := by
    rw [← lintegral_indicator_one measurableSet_Iio,
      ← hν ((Iio (q : ℝ)).indicator 1) (measurable_const.indicator measurableSet_Iio), ← win q,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    refine (U ha hl L hL b I hI hS q).trans ?_
    apply setLIntegral_congr_fun measurableSet_Ioo
    exact fun t ht => congrArg ENNReal.ofReal (eq t ht.1)
  refine (hν F hF).trans ((strict_windows_determine_positive_integral ν g hg hcq F hF).trans ?_)
  apply setLIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => congrArg (fun u => F t * ENNReal.ofReal u) (eq t ht).symm

end WP.V5.Local.BorderedSource
