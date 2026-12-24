import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.ObservationInjection
import Papers.WP.Proof.Spectral.CriticalMatching.BudgetedCuspidalExclusion.ActualCut
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.FiniteCutAnnulusGeometry
import Papers.WP.Proof.Spectral.Cusps.EisensteinResidualIdentification
import Papers.WP.Proof.Spectral.Funnel.LongWaist

/-! The cusp observations on disjoint compact transplanted pieces determine
the entire positive spectral window, with the original multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.LiteralCutTransplant
open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.CutCuspBands WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.ActualSourceNoncompact
open WP.V5.Stage1.ActualEisensteinResidual WP.V5.Stage1.ResidualCompletenessCandidate
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Spectral.FunnelLongWaist WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups _root_.Topology

/-- The actual compact supports suffice: their ambient cover neighborhoods
can be made disjoint while retaining the original local embeddings. -/
private theorem disjoint_cut_neighborhoods {k : ℕ}
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Fin k → Finset (Classes.Primitive Γ)) (z : Fin k → ℍ)
    (U K : ∀ i, Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i))))
    (hU : ∀ i, IsOpen (U i)) (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    (hDisjoint : Pairwise fun i j => Disjoint
      (FiniteCut.ambientMap Γ (F i) (z i) '' K i) (FiniteCut.ambientMap Γ (F j) (z j) '' K j)) :
    ∃ V : ∀ i, Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ (F i) (z i))),
      (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ V i ⊆ U i) ∧
      Pairwise fun i j => Disjoint
        (FiniteCut.ambientMap Γ (F i) (z i) '' V i) (FiniteCut.ambientMap Γ (F j) (z j) '' V j) := by
  let I (i : Fin k) := FiniteCut.ambientMap Γ (F i) (z i) '' K i
  have hI (i : Fin k) : IsClosed (I i) :=
    ((hK i).image (FiniteCut.ambientMap_continuous Γ (F i) (z i))).isClosed
  have hFilters : Pairwise (fun i j => Disjoint (𝓝ˢ (I i)) (𝓝ˢ (I j))) :=
    fun i j hij => disjoint_nhdsSet_nhdsSet (hI i) (hI j) (hDisjoint hij)
  obtain ⟨O, hO, hODisjoint⟩ := hFilters.exists_mem_filter_basis_of_disjoint
    (fun i => hasBasis_nhdsSet (I i))
  let V (i : Fin k) := U i ∩ (FiniteCut.ambientMap Γ (F i) (z i)) ⁻¹' O i
  refine ⟨V, ?_, ?_⟩
  · intro i
    refine ⟨(hU i).inter ((hO i).1.preimage (FiniteCut.ambientMap_continuous Γ (F i) (z i))),
      fun x hx => ⟨hKU i hx, (hO i).2 (mem_image_of_mem _ hx)⟩, inter_subset_left⟩
  · intro i j hij
    exact (hODisjoint hij).mono
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)
      (by rintro _ ⟨x, hx, rfl⟩; exact hx.2)

private theorem cut_transport_at_source
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ)
    (U : Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ F z))) (hU : IsOpen U)
    (hinj : Set.InjOn (FiniteCut.ambientMap Γ F z) U)
    (u : ActualPDE.Surface (FiniteCut.pieceGroup Γ F z) → ℂ) (x : U) :
    transport (cutCoverHomeomorph Γ F z U hU hinj) (fun y => u y.val)
      (FiniteCut.ambientMap Γ F z x.val) = u x.val := by
  let e := cutCoverHomeomorph Γ F z U hU hinj
  have h := transport_on e (fun y : U => u y.val) (e x)
  rw [e.symm_apply_apply] at h
  exact (cutCoverHomeomorph_coe Γ F z U hU hinj x) ▸ h

/-- Shrinking the embedding around the compact support leaves the actual
transplanted function unchanged on the target surface. -/
private theorem cut_transport_agrees_after_shrinking
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (F : Finset (Classes.Primitive Γ)) (z : ℍ)
    (U V : Set (ActualPDE.Surface (FiniteCut.pieceGroup Γ F z))) (hU : IsOpen U) (hV : IsOpen V)
    (hinj : Set.InjOn (FiniteCut.ambientMap Γ F z) U) (hVU : V ⊆ U)
    (u : ActualPDE.Surface (FiniteCut.pieceGroup Γ F z) → ℂ) (hSupport : tsupport u ⊆ V) :
    transport (cutCoverHomeomorph Γ F z V hV (hinj.mono hVU)) (fun y => u y.val) =
      transport (cutCoverHomeomorph Γ F z U hU hinj) (fun y => u y.val) := by
  funext y
  by_cases hyV : y ∈ FiniteCut.ambientMap Γ F z '' V
  · obtain ⟨x, hx, rfl⟩ := hyV
    exact (cut_transport_at_source Γ F z V hV (hinj.mono hVU) u ⟨x, hx⟩).trans
      (cut_transport_at_source Γ F z U hU hinj u ⟨x, hVU hx⟩).symm
  · rw [transport_off _ _ hyV]
    by_cases hyU : y ∈ FiniteCut.ambientMap Γ F z '' U
    · obtain ⟨x, hx, rfl⟩ := hyU
      rw [cut_transport_at_source Γ F z U hU hinj u ⟨x, hx⟩]
      exact (image_eq_zero_of_notMem_tsupport
        (fun hs => hyV (mem_image_of_mem _ (hSupport hs)))).symm
    · rw [transport_off _ _ hyU]

/-- Injectivity of the actual cusp averages on the whole window gives
subspace inclusion and equality of the restricted measures, before any
test, counting, atom or probability is selected. -/
private theorem residual_window_of_observation_injective
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
    (C : Cusps.CuspAtlas Γ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hSplit : Cusps.SpectralSplitIdentificationTarget C hG)
    (t : ℝ) {k : ℕ} (h : Fin k → ActualPDE.L2Space Γ)
    (hOrth : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (hInjective : Function.Injective
      ((actualCuspObservation Γ h).comp (actualWindowSpace Γ hG t).subtypeL)) :
    actualWindowSpace Γ hG t ≤ (Cusps.cuspidalSubspace C)ᗮ ∧
      (Cusps.cuspidalLowMeasure C hG).restrict {e | e.val ≤ t} = 0 ∧
      (Cusps.residualLowMeasure C hG).restrict {e | e.val ≤ t} =
        (ActualOperator.lowEnergyMeasure Γ hG).restrict {e | e.val ≤ t} ∧
      ∀ (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ), EisensteinIdentification Γ C E →
        (actualEisensteinResidueLowMeasure Γ C E).restrict {e | e.val ≤ t} =
          (ActualOperator.lowEnergyMeasure Γ hG).restrict {e | e.val ≤ t} := by
  have hZero (e : ActualOperator.LowEnergy) (hp : 0 < e.val) (ht : e.val ≤ t) :
      Cusps.cuspidalEigenspace C hG e.val = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hw := eigenspace_le_actualWindowSpace Γ hG t e hp ht hv.1
    have hzero : (⟨v, hw⟩ : actualWindowSpace Γ hG t) = 0 := by
      apply hInjective
      change actualCuspObservation Γ h v = actualCuspObservation Γ h 0
      rw [map_zero]
      exact actualCuspObservation_zero_on_cuspidal Γ C h hOrth v hv.2
    exact congrArg Subtype.val hzero
  let I := {e : ActualOperator.LowEnergy | e.val ≤ t}
  have hCusp : (Cusps.cuspidalLowMeasure C hG).restrict I = 0 :=
    Measure.restrict_eq_zero.mpr (cuspidal_window_zero_of_eigenspaces_bot Γ C hG t hZero)
  have hRes : (Cusps.residualLowMeasure C hG).restrict I =
      (ActualOperator.lowEnergyMeasure Γ hG).restrict I := by
    have hEq := congrArg (fun μ : Measure ActualOperator.LowEnergy => μ.restrict I) hSplit.2.2.2
    rw [Measure.restrict_add, hCusp, add_zero] at hEq
    exact hEq.symm
  refine ⟨?_, hCusp, hRes, ?_⟩
  · apply iSup_le
    intro e
    rw [hSplit.2.2.1 _ e.val.property, hZero _ e.property.1 e.property.2, bot_sup_eq]
    unfold Cusps.residualEigenspace
    split
    · exact inf_le_right
    · exact bot_le
  · intro E hE
    rw [← residualLowMeasure_eq_actual_eisenstein_residue_measure Γ C hG E hE
      (measure_ne_top _ _) hSplit.1 hSplit.2.1]
    exact hRes

section ActualCut

variable {k n : ℕ} (G : SurfaceGroup) (C : LabelledCuspGeometry G n)
  [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group)]

local notation "Δ" => C.lift.group
local notation "graphProof" => ActualOperator.closedDifferentialGraph_singleValued Δ

/-- The actual cut-cover transplant with disjoint compact trial supports
and observation bands. The formula uses the literal closed funnel energies.
The complete restricted measures are compared on the whole positive window.
The atlas classes of the annuli are derived from the original cut maps. -/
theorem compact_cut_observation_and_residual_window
    (hSplit : Cusps.SpectralSplitIdentificationTarget C.atlas graphProof)
    (t b ζ : ℝ) (ht : t < 1 / 4) (hb : 0 < b) (hζ : 0 ≤ ζ)
    (s : Fin k → Waist)
    (hβ : ∀ i, actualFunnelEnergy literalFunnelFamily (s i) ∈ Icc b (t - b))
    (F : Fin k → Finset (Classes.Primitive Δ)) (z : Fin k → ℍ)
    (hz : ∀ i, z i ∈ FiniteCut.cutOpen Δ (F i))
    (U : ∀ i, Set (ActualPDE.Surface (FiniteCut.pieceGroup Δ (F i) (z i))))
    (hU : ∀ i, IsOpen (U i))
    (hinj : ∀ i, Set.InjOn (FiniteCut.ambientMap Δ (F i) (z i)) (U i))
    (γ : ∀ i, FiniteCut.pieceGroup Δ (F i) (z i))
    (hγ : ∀ i, γ i ∈ primitiveParabolics (FiniteCut.pieceGroup Δ (F i) (z i)))
    (Q : Fin k → SL(2, ℝ))
    (hframe : ∀ i, inFrame (Q i) (γ i) = unipotent 1 ∨ inFrame (Q i) (γ i) = -unipotent 1)
    (e E : Fin k → ℝ) (he : ∀ i, 0 < e i) (heE : ∀ i, e i < E i) (hE : ∀ i, E i < 1 / 4)
    (u v : ∀ i, ActualPDE.Surface (FiniteCut.pieceGroup Δ (F i) (z i)) → ℂ)
    (hu : ∀ i, ActualPDE.IsSmoothSquareIntegrable (FiniteCut.pieceGroup Δ (F i) (z i)) (u i))
    (hv : ∀ i, MemLp (v i) 2 (ActualPDE.surfaceArea (FiniteCut.pieceGroup Δ (F i) (z i))))
    (hc : ∀ i, HasCompactSupport (u i))
    (hd : ∀ i w, ActualPDE.positiveHyperbolicExpression (FiniteCut.pieceGroup Δ (F i) (z i)) (u i) w =
      v i (OrbitSurface.projection (FiniteCut.pieceGroup Δ (F i) (z i)) w))
    (hres : ∀ i, ‖(hv i).toLp (v i) -
      (actualFunnelEnergy literalFunnelFamily (s i) : ℂ) • (hu i).2.toLp (u i)‖ ≤ ζ) :
    let _ := actualWindowSpace_finite Δ graphProof t
    let A := fun i => actualCuspBand (FiniteCut.pieceGroup Δ (F i) (z i))
      (γ i) (Q i) 1 (hframe i) (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
    let B := fun i => FiniteCut.ambientMap Δ (F i) (z i) '' A i
    let K := fun i => tsupport (u i) ∪ A i
    let geom := fun i => primitive_band_actual_geometry _ (γ i) (hγ i)
      (Q i) (hframe i) (e i) (E i) (he i) (heE i) (hE i)
    (∀ i, K i ⊆ U i) →
    (Pairwise fun i j => Disjoint
      (FiniteCut.ambientMap Δ (F i) (z i) '' K i) (FiniteCut.ambientMap Δ (F j) (z j) '' K j)) →
    (∀ i, inner ℂ (normalizedObservationL2 (FiniteCut.pieceGroup Δ (F i) (z i))
      (A i) (geom i).1 (geom i).2.2.2) ((hu i).2.toLp (u i)) = 1) →
    ∃ (f : Fin k → (ActualOperator.laplacian Δ graphProof).domain)
      (hB : ∀ i, MeasurableSet (B i))
      (hfinB : ∀ i, ActualPDE.surfaceArea Δ (B i) ≠ ⊤),
      let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
      (∀ i, ((f i : ActualPDE.L2Space Δ) : ActualPDE.Surface Δ → ℂ)
        =ᵐ[ActualPDE.surfaceArea Δ]
          transport (cutCoverHomeomorph Δ (F i) (z i) (U i) (hU i) (hinj i)) (fun x => u i x.val)) ∧
      (actualCuspObservation Δ h).comp (actualTrialMap Δ (fun i => (f i : ActualPDE.L2Space Δ))) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) ∧
      ‖actualCuspObservation Δ h‖ ≤ 1 ∧
      (∀ i, ‖actualWindowProjection Δ graphProof t (f i) - (f i : ActualPDE.L2Space Δ)‖ ≤ ζ / b) ∧
      ‖((actualCuspObservation Δ h).comp (actualWindowSpace Δ graphProof t).subtypeL).comp
        (actualProjectedTrialMap Δ graphProof t (fun i => (f i : ActualPDE.L2Space Δ))) -
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt k * (ζ / b) ∧
      (Module.finrank ℂ (actualWindowSpace Δ graphProof t) = k → Real.sqrt k * (ζ / b) < 1 →
        Function.Injective ((actualCuspObservation Δ h).comp (actualWindowSpace Δ graphProof t).subtypeL) ∧
        actualWindowSpace Δ graphProof t ≤ (Cusps.cuspidalSubspace C.atlas)ᗮ ∧
        (Cusps.cuspidalLowMeasure C.atlas graphProof).restrict {p | p.val ≤ t} = 0 ∧
        (Cusps.residualLowMeasure C.atlas graphProof).restrict {p | p.val ≤ t} =
          (ActualOperator.lowEnergyMeasure Δ graphProof).restrict {p | p.val ≤ t} ∧
        ∀ (Eis : Fin C.atlas.count → ℂ → ActualPDE.Surface Δ → ℂ), EisensteinIdentification Δ C.atlas Eis →
          (actualEisensteinResidueLowMeasure Δ C.atlas Eis).restrict {p | p.val ≤ t} =
            (ActualOperator.lowEnergyMeasure Δ graphProof).restrict {p | p.val ≤ t}) := by
  dsimp only
  intro hKU hdisjoint hobs
  let A := fun i => actualCuspBand (FiniteCut.pieceGroup Δ (F i) (z i))
    (γ i) (Q i) 1 (hframe i) (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
  let K (i : Fin k) := tsupport (u i) ∪ A i
  let geom (i : Fin k) := primitive_band_actual_geometry _ (γ i) (hγ i)
    (Q i) (hframe i) (e i) (E i) (he i) (heE i) (hE i)
  let : FiniteDimensional ℂ (actualWindowSpace Δ graphProof t) := actualWindowSpace_finite Δ graphProof t
  by_cases hk : k = 0
  · subst k
    let f : Fin 0 → (ActualOperator.laplacian Δ graphProof).domain := Fin.elim0
    let B := fun i => FiniteCut.ambientMap Δ (F i) (z i) '' A i
    let hB : ∀ i, MeasurableSet (B i) := fun i => Fin.elim0 i
    let hfinB : ∀ i, ActualPDE.surfaceArea Δ (B i) ≠ ⊤ := fun i => Fin.elim0 i
    let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
    let : Subsingleton (EuclideanSpace ℂ (Fin 0)) :=
      ⟨fun _ _ => by ext i; exact Fin.elim0 i⟩
    have horth : Orthonormal ℂ h := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    refine ⟨f, hB, hfinB, (fun i => Fin.elim0 i), Subsingleton.elim _ _,
      actualCuspObservation_norm_le_one Δ h horth, (fun i => Fin.elim0 i), ?_, ?_⟩
    · rw [Subsingleton.elim
        (((actualCuspObservation Δ h).comp (actualWindowSpace Δ graphProof t).subtypeL).comp
          (actualProjectedTrialMap Δ graphProof t (fun i => (f i : ActualPDE.L2Space Δ))))
        (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 0))), sub_self, norm_zero]
      positivity
    · intro hdim _
      let : Subsingleton (actualWindowSpace Δ graphProof t) := Module.finrank_zero_iff.mp hdim
      have hinjective : Function.Injective
          ((actualCuspObservation Δ h).comp (actualWindowSpace Δ graphProof t).subtypeL) :=
        fun _ _ _ => Subsingleton.elim _ _
      exact ⟨hinjective,
        residual_window_of_observation_injective Δ C.atlas graphProof hSplit t h
          (fun i => Fin.elim0 i) hinjective⟩
  have hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)) := by
    let i : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    let δ : Δ := ⟨(γ i).val, FiniteCut.pieceGroup_le Δ (F i) (z i) (γ i).property⟩
    have hδ : δ ∈ primitiveParabolics Δ :=
      (FiniteCut.promotePieceParabolic Δ (F i) (z i) (hz i) ⟨γ i, hγ i⟩).property
    obtain ⟨j, _, _⟩ := labelled_primitive_cusp_conjugacy G C δ hδ (Q i) (hframe i)
    exact actual_cusp_atlas_not_compact Δ C.atlas j
  have hK (i : Fin k) : IsCompact (K i) :=
    (hc i).union (isCompact_actualCuspBand _ _ _ _ _ (by norm_num) _ _)
  obtain ⟨V, hV, hdis⟩ := disjoint_cut_neighborhoods Δ F z U K hU hK hKU hdisjoint
  obtain ⟨f, hB, hfinB, hraw, _, _, hTF, hnorm, herror, hmatrix, hinject⟩ :=
    literal_cut_observation_injection_transported Δ graphProof t b ζ ht hb hζ hnc
      (fun i => actualFunnelEnergy literalFunnelFamily (s i)) hβ F z V (fun i => (hV i).1)
      (fun i => (hinj i).mono (hV i).2.2) hdis A (fun i => (geom i).1)
      (fun i => subset_union_right.trans (hV i).2.1) (fun i => (geom i).2.2.2)
      (fun i => (geom i).2.2.1) u v hu hv hc
      (fun i => subset_union_left.trans (hV i).2.1) hd hobs hres
  refine ⟨f, hB, hfinB, ?_, hTF, hnorm, herror, hmatrix, ?_⟩
  · intro i
    exact (hraw i).trans (Filter.Eventually.of_forall (congrFun
      (cut_transport_agrees_after_shrinking Δ (F i) (z i) (U i) (V i) (hU i) (hV i).1
        (hinj i) (hV i).2.2 (u i) (subset_union_left.trans (hV i).2.1))))
  intro hdim hsmall
  let B := fun i => FiniteCut.ambientMap Δ (F i) (z i) '' A i
  let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
  have hOrth (i : Fin k) : h i ∈ (Cusps.cuspidalSubspace C.atlas)ᗮ := by
    let δ : Δ := ⟨(γ i).val, FiniteCut.pieceGroup_le Δ (F i) (z i) (γ i).property⟩
    have hδ : δ ∈ primitiveParabolics Δ :=
      (FiniteCut.promotePieceParabolic Δ (F i) (z i) (hz i) ⟨γ i, hγ i⟩).property
    let A' := actualCuspBand Δ δ (Q i) 1 (hframe i)
      (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
    have heq : B i = A' := finite_cut_actual_band_image Δ (F i) (z i) (γ i) (Q i) (hframe i) _ _
    have hA' : MeasurableSet A' := heq ▸ hB i
    have hfin' : ActualPDE.surfaceArea Δ A' ≠ ⊤ := heq ▸ hfinB i
    have hvec : h i = normalizedObservationL2 Δ A' hA' hfin' := by
      dsimp only [h]
      congr 1
    rw [hvec]
    exact labelled_primitive_band_cuspidal_orthogonal G C δ hδ (Q i) (hframe i)
      (e i) (E i) (he i) (heE i) (hE i) hA' hfin'
  exact ⟨hinject hdim hsmall,
    residual_window_of_observation_injective Δ C.atlas graphProof hSplit t h hOrth (hinject hdim hsmall)⟩

end ActualCut

end WP.V5.Stage1.LiteralCutTransplant
