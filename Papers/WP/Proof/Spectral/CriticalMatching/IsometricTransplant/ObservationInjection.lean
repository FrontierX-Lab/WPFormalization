import Papers.WP.Proof.Spectral.CriticalMatching.Complement.ActualObservationInjection
import Papers.WP.Proof.Spectral.CriticalMatching.CuspObservationExclusion
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.DisjointObservations
import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.BandAtlasEquality
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps
import Papers.WP.Proof.Spectral.CriticalMatching.CuspidalDomination
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualTrialTransport
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.ActualArea
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.MetricMarking
import Papers.WP.Proof.Spectral.CriticalMatching.IsometricTransplant.PrimitiveAnnulus
import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.MovingBandObservation

/-! Lemma 15.8(b) for arbitrary local isometric markings of the original
compact observation trials and their actual cusp annuli. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.IsometricTransplant

open Set Filter MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Stage1.CriticalProjection WP.V5.Stage1.CriticalComplement
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.CutCuspBands WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.MovingObservation WP.V5.Stage1.MarkedQuotientTransport
open WP.V5.Stage1.ActualSourceNoncompact
open scoped UpperHalfPlane MatrixGroups _root_.Topology

private theorem actual_cusp_observation_residual_window
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (C : Cusps.CuspAtlas Δ) (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hSplit : ∀ lam ∈ Ico (0 : ℝ) (1/4),
      eigenspace (ActualOperator.laplacian Δ hG) lam =
        Cusps.cuspidalEigenspace C hG lam ⊔ Cusps.residualEigenspace C hG lam)
    (t : ℝ) {k : ℕ} (h : Fin k → ActualPDE.L2Space Δ)
    (hOrth : ∀ i, h i ∈ (Cusps.cuspidalSubspace C)ᗮ)
    (hInj : Function.Injective ((actualCuspObservation Δ h).comp (actualWindowSpace Δ hG t).subtypeL)) :
    actualWindowSpace Δ hG t ≤ (Cusps.cuspidalSubspace C)ᗮ ∧
      (Cusps.cuspidalLowMeasure C hG).restrict {e | e.val ≤ t} = 0 ∧
      (Cusps.residualLowMeasure C hG).restrict {e | e.val ≤ t} =
        (ActualOperator.lowEnergyMeasure Δ hG).restrict {e | e.val ≤ t} := by
  have hZero (e : ActualOperator.LowEnergy) (hp : 0 < e.val) (ht : e.val ≤ t) :
      Cusps.cuspidalEigenspace C hG e.val = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have hw := eigenspace_le_actualWindowSpace Δ hG t e hp ht hv.1
    have hv0 : (⟨v, hw⟩ : actualWindowSpace Δ hG t) = 0 := by
      apply hInj
      change actualCuspObservation Δ h v = actualCuspObservation Δ h 0
      rw [map_zero]
      exact actualCuspObservation_zero_on_cuspidal Δ C h hOrth v hv.2
    exact congrArg Subtype.val hv0
  have hRes (e : ActualOperator.LowEnergy) (hp : 0 < e.val) (ht : e.val ≤ t) :
      eigenspace (ActualOperator.laplacian Δ hG) e.val = Cusps.residualEigenspace C hG e.val := by
    rw [hSplit _ e.property, hZero e hp ht, bot_sup_eq]
  refine ⟨?_, Measure.restrict_eq_zero.mpr (cuspidal_window_zero_of_eigenspaces_bot Δ C hG t hZero), ?_⟩
  · apply iSup_le
    intro e
    rw [hRes _ e.property.1 e.property.2, Cusps.residualEigenspace, ite_eq_left (show 0 ≤ e.val.val ∧ e.val.val < 1/4 from e.val.property)]
    exact inf_le_right
  · let I := {e : ActualOperator.LowEnergy | e.val ≤ t}
    have hI : MeasurableSet I := measurableSet_le measurable_subtype_coe measurable_const
    ext s hs
    have hsI := hs.inter hI
    change (Cusps.residualLowMeasure C hG).restrict I s = (ActualOperator.lowEnergyMeasure Δ hG).restrict I s
    rw [Measure.restrict_apply hs, Measure.restrict_apply hs, Cusps.residualLowMeasure,
      ActualOperator.lowEnergyMeasure, Measure.sum_apply _ hsI, Measure.sum_apply _ hsI]
    apply tsum_congr
    intro e
    by_cases hp : 0 < e.val
    · simp only [ite_eq_left hp, Measure.smul_apply, Measure.dirac_apply' _ hsI]
      by_cases he : e ∈ s ∩ I
      · rw [PartialSpectral.multiplicity, hRes e hp he.2]
      · simp [he]
    · simp [hp]

/-- The original operator-norm and residual conclusion for local
isometric transplantations of the actual compact annuli constructed
in part (a). The target primitive marking and the original area
preservation are both proved from the same local metric isometries.
The transplantation may preserve or reverse orientation. -/
theorem actual_isometric_observation_and_residual_window {k n : ℕ}
    (G : SurfaceGroup) (C : LabelledCuspGeometry G n)
    [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    [IsFiniteMeasure (ActualPDE.surfaceArea C.lift.group)]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (hSplit : ∀ lam ∈ Ico (0 : ℝ) (1/4),
      eigenspace (ActualOperator.laplacian C.lift.group hG) lam =
        Cusps.cuspidalEigenspace C.atlas hG lam ⊔ Cusps.residualEigenspace C.atlas hG lam)
    (t b ζ : ℝ) (ht : t < 1/4) (hb : 0 < b) (hζ : 0 ≤ ζ)
    (β : Fin k → ℝ) (hβ : ∀ i, β i ∈ Icc b (t-b))
    (Γ : Fin k → Subgroup SL(2,ℝ))
    [∀ i, DiscreteTopology (Γ i)] [∀ i, IsCancelSMul (Γ i) ℍ]
    (U : ∀ i, Set (ActualPDE.Surface (Γ i))) (V : Fin k → Set (ActualPDE.Surface C.lift.group))
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i))
    (e : ∀ i, U i ≃ₜ V i)
    (hMetric : ∀ i (y : V i), ∃ L : Set (V i), IsOpen L ∧ y ∈ L ∧
      Isometry (fun x : L => ((e i).symm x.val).val))
    (γ : ∀ i, Γ i) (hγ : ∀ i, γ i ∈ primitiveParabolics (Γ i))
    (P : Fin k → SL(2,ℝ))
    (hFrame : ∀ i, inFrame (P i) (γ i) = unipotent 1 ∨ inFrame (P i) (γ i) = -unipotent 1)
    (l L : Fin k → ℝ) (hl : ∀ i, 0 < l i) (hlL : ∀ i, l i < L i) (hL : ∀ i, L i < 1/4)
    (u v : ∀ i, ActualPDE.Surface (Γ i) → ℂ)
    (hu : ∀ i, ActualPDE.IsSmoothSquareIntegrable (Γ i) (u i))
    (hv : ∀ i, MemLp (v i) 2 (OrbitSurface.area (Γ i)))
    (hc : ∀ i, HasCompactSupport (u i)) (hs : ∀ i, tsupport (u i) ⊆ U i)
    (hSourceGraph : ∀ i, ((hu i).2.toLp (u i), (hv i).toLp (v i)) ∈
      ActualOperator.closedDifferentialGraph (Γ i)) :
    let A := fun i => actualCuspBand (Γ i) (γ i) (P i) 1 (hFrame i) (cuspCutHeight 1 (L i)) (cuspCutHeight 1 (l i))
    let hA : ∀ i, MeasurableSet (A i) := fun i =>
      (isCompact_actualCuspBand (Γ i) (γ i) (P i) 1 (hFrame i) (by norm_num) _ _).isClosed.measurableSet
    let hAfin : ∀ i, OrbitSurface.area (Γ i) (A i) ≠ ⊤ := fun i => by
      change ActualPDE.surfaceArea (Γ i) (A i) ≠ ⊤
      rw [actual_period_band_area (Γ i) (γ i) (hγ i) (P i) (hFrame i) (l i) (L i) (hl i) (hlL i) (hL i)]
      exact ENNReal.ofReal_ne_top
    (∀ i, A i ⊆ U i) →
    (∀ i, inner ℂ ((hu i).2.toLp (u i))
      (normalizedObservationL2 (Γ i) (A i) (hA i) (hAfin i)) = 1) →
    (∀ i, ‖(hv i).toLp (v i) - (β i:ℂ) • (hu i).2.toLp (u i)‖ ≤ ζ) →
    let Δ := C.lift.group
    let B := fun i => transportedSet (e i) (A i)
    let fRaw := fun i => transport (e i) (fun x : U i => u i x.val)
    (Pairwise fun i j => Disjoint (tsupport (fRaw i) ∪ B i) (tsupport (fRaw j) ∪ B j)) →
    ∃ (f : Fin k → (ActualOperator.laplacian Δ hG).domain)
      (hB : ∀ i, MeasurableSet (B i)) (hfinB : ∀ i, OrbitSurface.area Δ (B i) ≠ ⊤),
      let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
      (∀ i, ((f i : ActualPDE.L2Space Δ) : ActualPDE.Surface Δ → ℂ) =ᵐ[OrbitSurface.area Δ] fRaw i) ∧
      (∀ i, ‖ActualOperator.laplacian Δ hG (f i)-(β i:ℂ) • (f i:ActualPDE.L2Space Δ)‖ ≤ ζ) ∧
      (actualCuspObservation Δ h).comp (actualTrialMap Δ (fun i => (f i:ActualPDE.L2Space Δ))) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k)) ∧
      ‖actualCuspObservation Δ h‖ ≤ 1 ∧
      (∀ i, ‖actualClosedWindowProjection Δ hG t (f i)-(f i:ActualPDE.L2Space Δ)‖ ≤ ζ/b) ∧
      ‖(actualCuspObservation Δ h).comp ((actualClosedWindowProjection Δ hG t).comp
        (actualTrialMap Δ (fun i => (f i:ActualPDE.L2Space Δ)))) -
          ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin k))‖ ≤ Real.sqrt k*(ζ/b) ∧
      (Module.finrank ℂ (actualWindowSpace Δ hG t)=k → Real.sqrt k*(ζ/b)<1 →
        Function.Injective ((actualCuspObservation Δ h).comp (actualWindowSpace Δ hG t).subtypeL) ∧
        actualWindowSpace Δ hG t ≤ (Cusps.cuspidalSubspace C.atlas)ᗮ ∧
        (Cusps.cuspidalLowMeasure C.atlas hG).restrict {p | p.val ≤ t} = 0 ∧
        (Cusps.residualLowMeasure C.atlas hG).restrict {p | p.val ≤ t} =
          (ActualOperator.lowEnergyMeasure Δ hG).restrict {p | p.val ≤ t}) := by
  intro A hA hAfin hAU hObs hResidual Δ B fRaw hDisjoint
  have hLocal (i : Fin k) : LocalHyperbolicInverse (Γ i) Δ (e i) :=
    localHyperbolicInverse_of_local_metric_isometry (Γ i) Δ (hV i) (e i) (hMetric i)
  have hMP (i : Fin k) : MeasurePreserving (e i) ((OrbitSurface.area (Γ i)).comap Subtype.val)
      ((OrbitSurface.area Δ).comap Subtype.val) :=
    local_hyperbolic_measurePreserving (Γ i) Δ (hU i) (hV i) (e i) (hLocal i)
  have hApos (i : Fin k) : 0 < OrbitSurface.area (Γ i) (A i) := by
    change 0 < ActualPDE.surfaceArea (Γ i) (A i)
    rw [actual_period_band_area (Γ i) (γ i) (hγ i) (P i) (hFrame i) (l i) (L i) (hl i) (hlL i) (hL i)]
    exact ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr (Real.sinh_lt_sinh.mpr (hlL i))))
  let : FiniteDimensional ℂ (actualWindowSpace Δ hG t) := actualWindowSpace_finite Δ hG t
  choose w hw hW using fun i => compact_smooth_in_actual_closed_graph (Γ i) (u i) (hu i) (hc i)
  have hLapSrc (i : Fin k) : (hv i).toLp (v i) = (hw i).toLp (w i) := by
    have hsub := (ActualOperator.closedDifferentialGraph (Γ i)).sub_mem (hSourceGraph i) (hW i).2
    have hz := ActualOperator.closedDifferentialGraph_singleValued (Γ i) _ hsub (by simp)
    exact sub_eq_zero.mp hz
  let vRaw := fun i => transport (e i) (fun x : U i => w i x.val)
  choose hF hV' hState using fun i =>
    actual_hyperbolic_raw_transport (Γ i) Δ (hV i) (e i) (hLocal i) (u i) (w i)
      (hu i) (hc i) (hs i) (hW i).1
  have hGraph (i : Fin k) : ((hF i).2.toLp (fRaw i),(hV' i).toLp (vRaw i)) ∈
      (ActualOperator.laplacian Δ hG).graph := by
    rw [ActualOperator.laplacian_graph]
    exact (hState i).2.2.1
  choose f hf hLap using fun i => (LinearPMap.mem_graph_iff _).mp (hGraph i)
  have hB (i : Fin k) : MeasurableSet (B i) := transportedSet_measurable (hU i) (hV i) (e i) (A i) (hA i)
  have hArea (i : Fin k) : OrbitSurface.area Δ (B i) = OrbitSurface.area (Γ i) (A i) :=
    transportedSet_measure (hU i) (hV i) (e i) _ _ (hMP i) (A i) (hA i) (hAU i)
  have hfinB (i : Fin k) : OrbitSurface.area Δ (B i) ≠ ⊤ := hArea i ▸ hAfin i
  have hposB (i : Fin k) : 0 < OrbitSurface.area Δ (B i) := hArea i ▸ hApos i
  let h := fun i => normalizedObservationL2 Δ (B i) (hB i) (hfinB i)
  have hOrth : Orthonormal ℂ h := disjoint_normalized_observations_orthonormal Δ B hB hfinB hposB
    (fun i j hij => (hDisjoint hij).mono subset_union_right subset_union_right)
  have hDiag (i : Fin k) : inner ℂ (h i) ((hF i).2.toLp (fRaw i)) = 1 := by
    rw [show inner ℂ (h i) ((hF i).2.toLp (fRaw i)) = _ from
      actual_transported_observation (Γ i) Δ (hU i) (hV i) (e i) (hMP i) (A i) (hA i) (hAU i)
        (hAfin i) (u i) (hu i).2 (hF i).2, ←inner_conj_symm, hObs i]
    simp
  have hKronecker (i j : Fin k) : inner ℂ (h i) (f j:ActualPDE.L2Space Δ) = if i=j then 1 else 0 := by
    rw [hf j]
    exact actual_kronecker_observations Δ B hB hfinB fRaw (fun i => (hF i).2) hDiag
      (fun i j hij => (hDisjoint hij).mono subset_union_right subset_union_left) i j
  have hRes (i : Fin k) : ‖ActualOperator.laplacian Δ hG (f i) - (β i:ℂ) • (f i:ActualPDE.L2Space Δ)‖ ≤ ζ := by
    rw [hLap i,hf i]
    exact (actual_transported_residual_norm (Γ i) Δ (hU i) (hV i) (e i) (hMP i)
      (u i) (w i) (β i)
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hsupp => hx (hs i hsupp)))
      (fun x hx => image_eq_zero_of_notMem_tsupport (fun hsupp => hx
        (hs i (actual_companion_tsupport_subset (Γ i) (u i) (w i) (hW i).1 hsupp))))
      (hu i).2 (hw i) (hF i).2 (hV' i)).trans_le ((hLapSrc i) ▸ hResidual i)
  have hRaw (i : Fin k) : ((f i:ActualPDE.L2Space Δ) : ActualPDE.Surface Δ → ℂ) =ᵐ[OrbitSurface.area Δ] fRaw i := by
    rw [hf i]
    exact (hF i).2.coeFn_toLp
  choose δ hδ Q hQ hBand using fun i => transported_actual_cusp_band_primitive (Γ i) Δ (e i) (hLocal i)
      (γ i) (hγ i) (P i) (hFrame i) (cuspCutHeight 1 (L i)) (cuspCutHeight 1 (l i))
      (cuspCutHeight_strictAnti 1 (by norm_num) (hl i) (hlL i))
      (cuspCutHeight_strictAnti 1 (by norm_num) ((hl i).trans (hlL i)) (hL i)) (hAU i)
  have hCusps (i : Fin k) : h i ∈ (Cusps.cuspidalSubspace C.atlas)ᗮ := by
    let B' := actualCuspBand Δ (δ i) (Q i) 1 (hQ i) (cuspCutHeight 1 (L i)) (cuspCutHeight 1 (l i))
    have hBB' : B i = B' := hBand i
    have hB' : MeasurableSet B' := hBB' ▸ hB i
    have hfinB' : OrbitSurface.area Δ B' ≠ ⊤ := hBB' ▸ hfinB i
    have he : h i = normalizedObservationL2 Δ B' hB' hfinB' := by
      dsimp only [h]
      congr 1
    rw [he]
    exact labelled_primitive_band_cuspidal_orthogonal G C (δ i) (hδ i) (Q i) (hQ i) (l i) (L i)
      (hl i) (hlL i) (hL i) hB' hfinB'
  have hProjection (i : Fin k) : ‖actualWindowProjection Δ hG t (f i)-(f i:ActualPDE.L2Space Δ)‖ ≤ ζ/b := by
    obtain ⟨j,_,_⟩ := labelled_primitive_cusp_conjugacy G C (δ i) (hδ i) (Q i) (hQ i)
    have hNC := actual_cusp_atlas_not_compact Δ C.atlas j
    rw [norm_sub_rev]
    exact actual_projection_state_error Δ hG t hNC ht (β i) b ζ hb (hβ i) (f i) (hRes i)
  have hDefect := observation_projected_trial_error_bound Δ hG t h
    (fun i => (f i : ActualPDE.L2Space Δ)) hOrth hKronecker (ζ/b) (div_nonneg hζ hb.le) hProjection
  have hTrialProjection :
      ((actualCuspObservation Δ h).comp (actualWindowSpace Δ hG t).subtypeL).comp
        (actualProjectedTrialMap Δ hG t (fun i => (f i : ActualPDE.L2Space Δ))) =
      (actualCuspObservation Δ h).comp ((actualWindowProjection Δ hG t).comp
        (actualTrialMap Δ (fun i => (f i : ActualPDE.L2Space Δ)))) := by
    apply ContinuousLinearMap.ext
    intro a
    rfl
  refine ⟨f,hB,hfinB,hRaw,hRes,observation_trial_eq_id Δ h _ hKronecker,
    actualCuspObservation_norm_le_one Δ h hOrth,?_,?_,?_⟩
  · simpa only [actualClosedWindowProjection_eq Δ hG t] using hProjection
  · rw [actualClosedWindowProjection_eq Δ hG t, ← hTrialProjection]
    exact hDefect
  · intro hd hr
    have hInjective := observation_injective_of_near_identity Δ hG t h
      (actualProjectedTrialMap Δ hG t (fun i => (f i : ActualPDE.L2Space Δ))) hd (hDefect.trans_lt hr)
    exact ⟨hInjective,actual_cusp_observation_residual_window Δ C.atlas hG hSplit t h hCusps hInjective⟩

end WP.V5.Stage1.IsometricTransplant
