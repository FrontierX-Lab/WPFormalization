import Papers.WP.Proof.Local.GenuineCutModuli.ActualFixedWPFromOriginalSections
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSliceOrbifold

/-! The original complete-cusped chart and measure are the literal zero
face of the fixed physical auxiliary WP family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedWP

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal

universe u v w

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {g n : ℕ} {st : WP.Stable g n} (S : ClassicalWPTypeSource SB g n st)

local notation "P" => S.referencePeripheral

/-- The exact original zero-slice identification combines the actual fixed
physical auxiliary measures with the original cusped WP measure. -/
theorem exists_actual_reference_auxiliary_family_of_length_sections
    (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hSections : ∀ (K : Fin n → ℝ), (∀ j, 0 ≤ K j) → ∀ (E : ReferencePants S.reference P g)
      (ell : PositiveInternalCuffLengths g n),
      ∃ (U : Set (PositiveInternalCuffLengths g n)), IsOpen U ∧ ell ∈ U ∧
        ∃ s : U → MarkedClass P K, Continuous s ∧
          ∀ z : U, ∀ ρ : MarkedRepresentation P K, toMarkedClass ρ = s z →
            ∀ i, physicalLength (ρ.val.hom (E.axis i).deck) = z.val.val i) :
    Nonempty (ClassicalAuxiliaryFamily S) := by
  classical
  let M := S.markingGroup
  let action := fun L => actualBorderedInversePrecompositionAction P L M
  let Z := actualZeroSliceIdentification P
  let L₀ : Fin n → ℝ := fun _ => 0
  let E := Z.moduli.toMeasurableEquiv.trans S.moduli
  let μ₀ := (G.wpMeasure g n L₀).map E.symm
  let F₀ := actualZeroSliceCoordinates S.fn
  let Data (L : Fin n → ℝ) := Σ F : ClassicalFNCoordinates S.pants L,
    {ν : Measure (Moduli P L) // ν univ ≠ ⊤ ∧ Nonempty (OrbifoldMeasureCharts P F M (action L) ν)}
  have hFinite₀ : μ₀ univ ≠ ⊤ := by
    rw [Measure.map_apply E.symm.measurable MeasurableSet.univ,preimage_univ]
    exact G.finite_volume g n L₀ st (fun _ => le_rfl)
  have hAtlas₀ : Nonempty (OrbifoldMeasureCharts P F₀ M (action L₀) μ₀) :=
    actual_zero_slice_orbifold_charts S.fn S.markingAction S.moduli _ S.charts
  let zero : Data L₀ := ⟨F₀,μ₀,hFinite₀,hAtlas₀⟩
  have hAny (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : Nonempty (Data L) := by
    obtain ⟨F,ν,hAtlas,_,hFinite,_⟩ :=
      exists_actual_finite_fixed_WP_of_original_length_sections l S.pants L hL hSections
    refine ⟨⟨F,ν,hFinite,?_⟩⟩
    change Nonempty (OrbifoldMeasureCharts P F S.markingGroup
      (actualBorderedInversePrecompositionAction P L S.markingGroup) ν)
    rw [S.markingGroup.eq_actual]
    exact hAtlas
  let a (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) : Data L :=
    if h : L = L₀ then h.symm ▸ zero else (hAny L hL).some
  have hA₀ : a L₀ (fun _ => le_rfl) = zero := by simp [a]
  refine ⟨{
    coordinates := fun L hL => (a L hL).1
    action := fun L _ => action L
    measure := fun L hL => (a L hL).2.val
    finite := fun L hL => (a L hL).2.property.1
    charts := fun L hL => (a L hL).2.property.2.some
    zero := Z
    zero_coordinates := ?_
    zero_action := ?_
    zero_measure := ?_ }⟩
  · intro x
    change (a L₀ (fun _ => le_rfl)).1.chart x = _
    rw [hA₀]
    rfl
  · intro a x
    rw [S.markingAction.eq_actual]
    exact actual_zero_slice_marking_action S.markingGroup a x
  · change MeasurePreserving E (a L₀ (fun _ => le_rfl)).2.val (G.wpMeasure g n L₀)
    rw [hA₀]
    exact ⟨E.measurable,E.map_map_symm⟩

end WP.V5.Local.BorderedWP
