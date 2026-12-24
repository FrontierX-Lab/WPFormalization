import Papers.WP.Proof.Local.WeilPetersson.ActualOriginalLabelledCuspSource
import Papers.WP.Proof.Local.WeilPetersson.MarkedChartSection
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalMarkedFrickeGlobalSection
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualZeroSlice
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

/-! The actual cofinite quotient carries Borel represented deck groups,
selected through the original orbifold charts and the actual normalized
marked holonomies. The cusp atlases use exactly that group at every point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.WPSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {n g : ℕ} (P : PeripheralSystem R.val n)

/-- The actual represented group has a Borel Chabauty state. Hit and miss
events test the countable family of genuine reference deck evaluations. -/
theorem measurable_actual_marked_image_state :
    Measurable (fun ρ : FN.MarkedRepresentation P => (FN.markedImage ρ).val) := by
  let : SecondCountableTopology SubgroupState :=
    WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  let f (ρ : FN.MarkedRepresentation P) : SubgroupState := (FN.markedImage ρ).val
  have hM : (inferInstance : MeasurableSpace SubgroupState) =
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  let m : MeasurableSpace (FN.MarkedRepresentation P) := inferInstance
  have hEval (a : Deck R.val) : Measurable (fun ρ : FN.MarkedRepresentation P => ρ.val.hom a) :=
    (continuous_representation_evaluation R a).measurable.comp measurable_subtype_coe
  have hTest (U : Set PSL2) :
      f ⁻¹' hit U = ⋃ a : Deck R.val, (fun ρ : FN.MarkedRepresentation P => ρ.val.hom a) ⁻¹' U := by
    ext ρ
    constructor
    · rintro ⟨_,⟨a,rfl⟩,hU⟩
      exact mem_iUnion.mpr ⟨a,hU⟩
    · intro hU
      obtain ⟨a,ha⟩ := mem_iUnion.mp hU
      exact ⟨ρ.val.hom a,⟨a,rfl⟩,ha⟩
  have h : @Measurable (FN.MarkedRepresentation P) SubgroupState m
      (MeasurableSpace.generateFrom chabautySubbasis) f := by
    apply measurable_generateFrom
    rintro S (⟨U,hU,rfl⟩ | ⟨K,hK,rfl⟩)
    · rw [hTest]
      exact MeasurableSet.iUnion fun a => hEval a hU.measurableSet
    · have hEq : miss K = (hit K)ᶜ := by
        ext Γ
        exact (Set.not_nonempty_iff_eq_empty.trans Set.disjoint_iff_inter_eq_empty.symm).symm
      rw [hEq, preimage_compl, hTest]
      exact (MeasurableSet.iUnion fun a => hEval a hK.isClosed.measurableSet).compl
  exact Eq.mp (congrArg (fun A : MeasurableSpace SubgroupState =>
    @Measurable (FN.MarkedRepresentation P) SubgroupState m A f) hM.symm) h

private def cofiniteRepOfZeroTotal (ρ : TotalRepresentation P univ) :
    FN.MarkedRepresentation P :=
  ⟨ρ.val.2,(BorderedWP.actual_zero_mixedAdmissible_iff P _).mp
    (all_zero_face ρ.val.1 ▸ ρ.property)⟩

private def zeroTotalMarkedToCofinite : TotalMarkedClass P univ → MarkedClass P :=
  Quot.map (cofiniteRepOfZeroTotal P) (fun _ _ h => h.2)

/-- Actual framed normalized representatives of every actual marked
cofinite point are chosen continuously by the genuine two axial word section. -/
theorem exists_continuous_cofinite_marked_representative :
    ∃ s : MarkedClass P → FN.MarkedRepresentation P,
      Continuous s ∧ RightInverse s toMarkedClass := by
  obtain ⟨σ,hσ,hInv⟩ := exists_continuous_actual_totalMarkedFricke_section P univ
  let i := markedSlice P (zeroFace n) ∘ (BorderedWP.actualZeroSliceIdentification P).marked.symm
  refine ⟨cofiniteRepOfZeroTotal P ∘ σ ∘ i, ?_,?_⟩
  · have hRead : Continuous (cofiniteRepOfZeroTotal P) :=
      (continuous_snd.comp continuous_subtype_val).subtype_mk _
    exact hRead.comp (hσ.comp ((continuous_markedSlice P (zeroFace n)).comp
      (BorderedWP.actualZeroSliceIdentification P).marked.symm.continuous))
  · intro x
    change zeroTotalMarkedToCofinite P (totalMarkedProjection P univ (σ (i x))) = x
    rw [hInv]
    induction x using Quot.ind
    rfl

/-- A real orbifold atlas on the actual complete-cusped quotient supplies a
Borel original marked representative, Borel actual group states and literal
labelled cusp geometry, all on the same selected groups. -/
theorem exists_borel_actual_cusp_source_of_orbifold_charts
    {D : ReferencePants R P g} (F : ClassicalFNCoordinates D)
    (ρ₀ : FN.MarkedRepresentation P)
    (h₀ : ∀ j, PositiveParabolicPSL (ρ₀.val.hom (P.generator j)))
    {M : GeometricMarkingGroup P} (A : InversePrecompositionAction P M)
    {μ : Measure (UnmarkedClass P)} (O : OrbifoldMeasureCharts P F M A (MeasurableEquiv.refl _) μ) :
    ∃ s : UnmarkedClass P → FN.MarkedRepresentation P, Measurable s ∧
      RightInverse s toUnmarkedClass ∧
      Measurable (fun x => (FN.markedImage (s x)).val) ∧
      ∃ C : ∀ x, LabelledCuspGeometry (FN.markedImage (s x)) n,
        ∀ ρ : FN.MarkedRepresentation P,
          IsSameLabelledSource P ρ (FN.markedImage (s (toUnmarkedClass ρ)))
            (C (toUnmarkedClass ρ)).peripheral := by
  obtain ⟨σ,hσ,hσq⟩ := exists_measurable_marked_section_of_charts P A F
    (MeasurableEquiv.refl _) O
  obtain ⟨τ,hτ,hτq⟩ := exists_continuous_cofinite_marked_representative P
  let s := τ ∘ σ
  have hs : Measurable s := hτ.measurable.comp hσ
  have hsq : RightInverse s toUnmarkedClass := by
    intro x
    change forgetMarking P (toMarkedClass (τ (σ x))) = x
    rw [hτq,hσq]
  exact ⟨s,hs,hsq,(measurable_actual_marked_image_state P).comp hs,
    exists_actual_labelled_cusp_source_of_FN_coordinates F ρ₀ h₀ s hsq⟩

end WP.V5.Local.WPSource
