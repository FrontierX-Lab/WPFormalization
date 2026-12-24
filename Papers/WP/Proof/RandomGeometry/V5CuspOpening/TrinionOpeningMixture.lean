import Papers.WP.Proof.Local.BorderedSource.SliceSource
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualWPMixture
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCOneLeafMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedMarkedPantsFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.RandomGeometry.PantsMomentAsymptoticsStarVolume

/-! The two boundary cases of (O.1). At zero length the exact relabelling
is the identity. For three ends the literal one-leaf positive code has
mass one and the unique fixed-length trinion has WP mass one. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.CuspOpening

open Set MeasureTheory
open scoped ENNReal
open WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Geometry
open WP.V5.DenseGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry P}

/-- A boundary of length zero is the original cusp with its original label. -/
theorem opening_zero_identity (G : WeilPeterssonGeometry P) (n : ℕ) (hn : 3 ≤ n) :
    let L := oneBoundaryLengths n 0
    let p := cuspVolume G 0 n / wpVolume G 0 n L
    p = 1 ∧ ∃ F : G.Moduli 0 n (fun _ => 0) ≃ᵐ G.Moduli 0 n L,
      (∀ X, HEq (F X) X) ∧
      ∃ R : Measure (G.Moduli 0 n L), IsProbabilityMeasure R ∧
        oneBoundaryWPProbability G n 0 =
          ENNReal.ofReal p • Measure.map F (wpProbability G 0 n) + ENNReal.ofReal (1-p) • R := by
  have hs : WP.Stable 0 n := by unfold WP.Stable; omega
  have hp := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega)
  have hm : G.wpMeasure 0 n (fun _ => 0) univ ≠ 0 := by
    intro h
    rw [cuspVolume,wpVolume,h,ENNReal.toReal_zero] at hp
    exact lt_irrefl _ hp
  have hP := wpProbability_isProbabilityMeasure G 0 n hs hm
  dsimp only [oneBoundaryWPProbability]
  rw [show oneBoundaryLengths n 0 = fun _ => 0 by funext i; simp [oneBoundaryLengths]]
  rw [← show cuspVolume G 0 n = wpVolume G 0 n (fun _ => 0) from rfl,div_self hp.ne']
  refine ⟨rfl,MeasurableEquiv.refl _,fun _ => HEq.rfl,wpProbability G 0 n,hP,?_⟩
  change wpProbability G 0 n =
    ENNReal.ofReal 1 • Measure.map id (wpProbability G 0 n) +
      ENNReal.ofReal (1-1) • wpProbability G 0 n
  rw [Measure.map_id,ENNReal.ofReal_one,one_smul,sub_self,ENNReal.ofReal_zero,zero_smul,add_zero]

/-- A vertex of degree at least two cannot carry just one remaining leaf. -/
theorem trinion_higher_opening_measure_zero (L : ℝ) :
    higherOpeningMeasure 1 L = 0 := by
  classical
  have hSize (k : ℕ) (s : Fin (k+2) → Shape) : (∑ i, (s i).numLeaves) ≠ 1 := by
    have hle : k+2 ≤ ∑ i, (s i).numLeaves := by
      calc
        k+2 = ∑ _i : Fin (k+2), (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => (s i).numLeaves_pos)
    omega
  ext A hA
  simp [higherOpeningMeasure,hSize]

/-- The two inserted zero-dimensional labels have exactly the unit
mass at the prescribed one-leaf angular code. -/
theorem trinion_positive_opening_code (L : ℝ) :
    positiveOpeningMeasure 1 L =
      Measure.dirac (openingCodeInsertion 1 (actualBCOneLeafTree,1)) := by
  rw [positiveOpeningMeasure,trinion_higher_opening_measure_zero,Measure.map_zero,add_zero,
    opening_leaf_measure_eq_insert,
    ←Measure.map_smul _ (opening_code_insertion_measurable 1).aemeasurable,
    actual_labelled_cell_one_leaf,Measure.map_dirac' (opening_code_insertion_measurable 1)]

variable {H : HyperbolicCurveGeometry G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {hs : WP.Stable 0 3} {W : ClassicalWPTypeSource B 0 3 hs}

/-- In the trinion case every realization lands in the same marked-length
moduli class. The positive pushforward here uses the actual WP volume. -/
theorem trinion_positive_chart_pushforward (S : ClassicalBorderedTypeSource W)
    {L : ℝ} (hL : 0 ≤ L) :
    ∃ decode : PositiveOpeningCode 1 → G.Moduli 0 3 (oneBoundaryLengths 3 L),
      Measurable decode ∧
      (∀ (c : PositiveOpeningCode 1)
        (ρ : BorderedWP.MarkedRepresentation W.referencePeripheral (oneBoundaryLengths 3 L)),
        decode c = S.toOriginal _ (oneBoundaryLengths_nonneg 3 L hL) (BorderedWP.toModuli ρ)) ∧
      Measure.map decode (positiveOpeningMeasure 1 L) =
        G.wpMeasure 0 3 (oneBoundaryLengths 3 L) := by
  let l := oneBoundaryLengths 3 L
  have hl := oneBoundaryLengths_nonneg 3 L hL
  let e := S.toOriginal l hl
  obtain ⟨ρ⟩ := exists_actual_prescribed_marked_mixed_pants W.reference W.referencePeripheral
    W.pants l hl
  let y := e (BorderedWP.toModuli ρ)
  let _ := BorderedWP.actual_moduli_pants_subsingleton (L := l) W.pants
  let : Subsingleton (G.Moduli 0 3 l) :=
    ⟨fun a b => e.symm.injective (Subsingleton.elim _ _)⟩
  have hV : wpVolume G 0 3 l = 1 := by
    rw [WP.Geometry.wpVolume_eq_boundaryVolumeModel P G 0 3 l hs hl]
    exact pants_boundary_volume_genus_zero_three P l
  have hMass : G.wpMeasure 0 3 l univ = 1 := by
    have h := congrArg ENNReal.ofReal hV
    rwa [wpVolume,ENNReal.ofReal_toReal (G.finite_volume 0 3 l hs hl),ENNReal.ofReal_one] at h
  refine ⟨fun _ => y,measurable_const,fun _ _ => Subsingleton.elim _ _,?_⟩
  rw [trinion_positive_opening_code,Measure.map_const,
    Measure.dirac_apply_of_mem (mem_univ _),one_smul]
  ext U hU
  rcases U.eq_empty_or_nonempty with h | ⟨z,hz⟩
  · rw [h,measure_empty,measure_empty]
  · have hu : U = univ := eq_univ_of_forall fun t => (Subsingleton.elim z t) ▸ hz
    rw [hu,Measure.dirac_apply_of_mem (mem_univ _),hMass]

end WP.V5.CuspOpening
