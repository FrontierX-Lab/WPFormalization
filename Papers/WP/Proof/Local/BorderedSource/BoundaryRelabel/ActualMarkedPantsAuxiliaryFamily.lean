import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedMarkedPantsFN
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceOrbifold
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.Spectral.Huang.NativeQuadraticWaist.NativePantsVolume

/-! All actual pants fibres use the same reference marking group, and the
cusped source fixes the exact orbifold mass on every boundary tuple. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.BorderedWP

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.Joint

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {hs : WP.Stable 0 3}
  (S : ClassicalWPTypeSource B 0 3 hs)

private theorem originalWPMeasure_pants_univ (hstable : WP.Stable 0 3) (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    G.wpMeasure 0 3 L univ = 1 := by
  apply ENNReal.toReal_eq_toReal_iff' (G.finite_volume 0 3 L hstable hL) ENNReal.one_ne_top |>.mp
  simpa only [ENNReal.toReal_one,wpVolume] using
    WP.V5.Spectral.NativeQuadraticWaistProof.actual_pants_volume G L hL

private def actualPantsCoordinatesOfRepresentatives
    (stock : ∀ (L : Fin 3 → ℝ), (∀ i, 0 ≤ L i) →
      Nonempty (MarkedRepresentation S.referencePeripheral L))
    (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) : ClassicalFNCoordinates S.pants L :=
  if h : L = fun _ => 0 then
    h.symm ▸ actualZeroSliceCoordinates S.fn
  else actualFixedMarkedPantsCoordinates S.pants (Classical.choice (stock L hL))

private theorem actualPantsCoordinatesOfRepresentatives_zero
    (stock : ∀ (L : Fin 3 → ℝ), (∀ i, 0 ≤ L i) →
      Nonempty (MarkedRepresentation S.referencePeripheral L)) :
    actualPantsCoordinatesOfRepresentatives S stock (fun _ => 0) (fun _ => le_rfl) =
      actualZeroSliceCoordinates S.fn := by
  simp [actualPantsCoordinatesOfRepresentatives]

private theorem actual_pants_stabilizer_eq_top
    (L : Fin 3 → ℝ) (x : MarkedClass S.referencePeripheral L) :
    actualStabilizer S.referencePeripheral L
      (actualBorderedInversePrecompositionAction S.referencePeripheral L S.markingGroup) x = ⊤ := by
  let : Subsingleton (MarkedClass S.referencePeripheral L) := actual_marked_pants_subsingleton S.pants
  ext a
  refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
  change move S.referencePeripheral L
    (actualBorderedInversePrecompositionAction S.referencePeripheral L S.markingGroup) a x = x
  exact Subsingleton.elim _ _

/-- The original cusped probability mass forces the common actual stabilizer
weight on every labelled physical pants tuple. -/
theorem actual_marked_pants_orbifold_mass_one
    (L : Fin 3 → ℝ) (F : ClassicalFNCoordinates S.pants L)
    {μ : Measure (Moduli S.referencePeripheral L)}
    (O : OrbifoldMeasureCharts S.referencePeripheral F S.markingGroup
      (actualBorderedInversePrecompositionAction S.referencePeripheral L S.markingGroup) μ) :
    μ univ = 1 := by
  let P := S.referencePeripheral
  let E := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv.trans S.moduli
  obtain ⟨O₀⟩ := actual_zero_slice_orbifold_charts S.fn S.markingAction S.moduli
    (G.wpMeasure 0 3 (fun _ => 0)) S.charts
  have h₀ : ((G.wpMeasure 0 3 (fun _ => 0)).map E.symm) univ = 1 := by
    rw [Measure.map_apply E.symm.measurable MeasurableSet.univ, preimage_univ]
    exact originalWPMeasure_pants_univ hs (fun _ => 0) (fun _ => le_rfl)
  calc
    μ univ = (Nat.card (actualStabilizer P L
        (actualBorderedInversePrecompositionAction P L S.markingGroup) (O.centre 0)) : ℝ≥0∞)⁻¹ :=
      actual_pants_orbifold_mass F O
    _ = ((G.wpMeasure 0 3 (fun _ => 0)).map E.symm) univ := by
      rw [actual_pants_orbifold_mass (actualZeroSliceCoordinates S.fn) O₀,
        actual_pants_stabilizer_eq_top S, actual_pants_stabilizer_eq_top S]
    _ = 1 := h₀

/-- Literal stock on all prescribed faces, together with the original cusp
atlas, gives the full auxiliary pants family on the original raw slices. -/
def actualMarkedPantsAuxiliaryFamily
    (stock : ∀ (L : Fin 3 → ℝ), (∀ i, 0 ≤ L i) →
      Nonempty (MarkedRepresentation S.referencePeripheral L)) :
    ClassicalAuxiliaryFamily S := by
  let P := S.referencePeripheral
  let F := actualPantsCoordinatesOfRepresentatives S stock
  let C := fun L => actualBorderedInversePrecompositionAction P L S.markingGroup
  let E := (actualZeroSliceIdentification P).moduli.toMeasurableEquiv.trans S.moduli
  have hExist (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i) :
      ∃ μ : Measure (Moduli P L), μ univ ≠ ⊤ ∧
        Nonempty (OrbifoldMeasureCharts P (F L hL) S.markingGroup (C L) μ) :=
    exists_actual_fixed_marked_pants_orbifold S.pants S.markingGroup (F L hL) hL
  let μ := fun L hL => Classical.choose (hExist L hL)
  let O := fun L hL => Classical.choice (Classical.choose_spec (hExist L hL)).2
  refine {
    coordinates := F
    action := fun L _ => C L
    measure := μ
    finite := fun L hL => (Classical.choose_spec (hExist L hL)).1
    charts := O
    zero := actualZeroSliceIdentification P
    zero_coordinates := ?_
    zero_action := ?_
    zero_measure := ?_ }
  · intro x
    rw [show F (fun _ => 0) (fun _ => le_rfl) = actualZeroSliceCoordinates S.fn from
      actualPantsCoordinatesOfRepresentatives_zero S stock]
    rfl
  · intro a x
    rw [S.markingAction.eq_actual]
    exact actual_zero_slice_marking_action S.markingGroup a x
  · have hF : F (fun _ => 0) (fun _ => le_rfl) = actualZeroSliceCoordinates S.fn :=
      actualPantsCoordinatesOfRepresentatives_zero S stock
    obtain ⟨O₀⟩ := actual_zero_slice_orbifold_charts S.fn S.markingAction S.moduli
      (G.wpMeasure 0 3 (fun _ => 0)) S.charts
    have hO : OrbifoldMeasureCharts P (actualZeroSliceCoordinates S.fn) S.markingGroup
        (C (fun _ => 0)) (μ (fun _ => 0) (fun _ => le_rfl)) :=
      hF ▸ O (fun _ => 0) (fun _ => le_rfl)
    have hμ : μ (fun _ => 0) (fun _ => le_rfl) =
        (G.wpMeasure 0 3 (fun _ => 0)).map E.symm := by
      have hSub : Subsingleton (Moduli P (fun _ => 0)) := actual_moduli_pants_subsingleton S.pants
      let : Subsingleton (Moduli P (fun _ => 0)) := hSub
      apply Measure.ext
      intro s _hs
      rcases s.eq_empty_or_nonempty with h | ⟨x,hx⟩
      · simp [h]
      · have he : s = univ := eq_univ_of_forall fun y => Subsingleton.elim x y ▸ hx
        rw [he, actual_marked_pants_orbifold_mass_one S _ _ hO,
          actual_marked_pants_orbifold_mass_one S _ _ O₀]
    exact ⟨E.measurable, hμ ▸ E.map_map_symm⟩

/-- The independently constructed mixed pants stock realizes the entire
auxiliary family on the original marked and unmarked pants spaces. -/
def actualLiteralPantsAuxiliaryFamily : ClassicalAuxiliaryFamily S :=
  actualMarkedPantsAuxiliaryFamily S
    (WP.V5.Local.BorderedSource.exists_actual_prescribed_marked_mixed_pants
      S.reference S.referencePeripheral S.pants)

end WP.V5.Local.BorderedWP
