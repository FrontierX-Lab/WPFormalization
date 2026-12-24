import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafLowerCount

/-! Uniform lower count for isolated actual two-cusp pants at the sublinear
scale. The budget is fixed before the cardinality of the selected family. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.ModelCoreBudget WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.LiteralCutTransplant
open WP.V5.Stage1.LocalTrialTransport WP.V5.Stage1.CuspObservation WP.V5.Stage1.IsometricTransplant
open scoped UpperHalfPlane MatrixGroups ENNReal InnerProductSpace

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Both spectra count exactly the same actual positive eigenspaces below the
fixed threshold, retaining the multiplicities of all modes. -/
theorem point_spectral_prefix_eq (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (t : ℝ) (ht : t < 1 / 4) :
    pointSpectralMeasure (ActualOperator.laplacian Γ hG) (Ioc 0 t) =
      ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} := by
  classical
  rw [pointSpectralMeasure, Measure.sum_apply _ measurableSet_Ioc, ActualOperator.lowEnergyMeasure,
    Measure.sum_apply _ (measurableSet_le measurable_subtype_coe measurable_const)]
  have he : (fun e : ActualOperator.LowEnergy =>
      (if 0 < e.val then multiplicity (ActualOperator.laplacian Γ hG) e.val • Measure.dirac e
        else (0 : Measure ActualOperator.LowEnergy)) {e | e.val ≤ t}) =
        fun (e : ActualOperator.LowEnergy) =>
          (multiplicity (ActualOperator.laplacian Γ hG) e.val • Measure.dirac e.val) (Ioc 0 t) := by
    funext e
    by_cases h0 : 0 < e.val <;> by_cases h1 : e.val ≤ t <;>
      simp [h0, h1, Measure.smul_apply, mem_Ioc]
  rw [he]
  let W : Set ℝ := Ico 0 (1 / 4)
  let K (e : ℝ) := (multiplicity (ActualOperator.laplacian Γ hG) e • Measure.dirac e) (Ioc 0 t)
  change (∑' e : ℝ, K e) = ∑' e : W, K e.val
  rw [tsum_subtype W K]
  apply tsum_congr
  intro e
  by_cases he' : e ∈ W
  · rw [indicator_of_mem he']
  · rw [indicator_of_notMem he']
    have he'' : e ∉ Ioc (0 : ℝ) t := fun h =>
      he' ⟨h.1.le, h.2.trans_lt ht⟩
    simp [K, Measure.smul_apply, he'']

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Transplantation of the actual cut trials loses at most one global
constant, with one residual margin valid for every finite family size. -/
theorem budgeted_isolated_pants_lower_count {k : ℕ}
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
    (t ζ T : ℝ) (ht : 0 < t) (ht4 : t < 1 / 4) (hζ : 0 ≤ ζ)
    (β : Fin k → ℝ) (hβ : ∀ i, β i + ζ ≤ t)
    (F : Fin k → Finset (Classes.Primitive Γ)) (z : Fin k → ℍ)
    (hTrials : ∀ i, ActualBudgetedCutTrial Γ (F i) (z i) (β i) ζ T)
    (hinj : ∀ i, InjOn (ambientMap Γ (F i) (z i)) (coreNeighborhood Γ (F i) (z i) (T + 1)))
    (hdis : Pairwise (fun i j => Disjoint
      (ambientMap Γ (F i) (z i) '' coreNeighborhood Γ (F i) (z i) (T + 1))
      (ambientMap Γ (F j) (z j) '' coreNeighborhood Γ (F j) (z j) (T + 1)))) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} := by
  classical
  choose γ hγ P hf e E he heE hE u v hu hv hA hfin hstate using hTrials
  let A := fun i => actualCuspBand (pieceGroup Γ (F i) (z i)) (γ i) (P i) 1 (hf i)
    (cuspCutHeight 1 (E i)) (cuspCutHeight 1 (e i))
  let U := fun i => coreNeighborhood Γ (F i) (z i) (T + 1)
  have hU (i : Fin k) : IsOpen (U i) := coreNeighborhood_open Γ (F i) (z i) (T + 1)
  have hContain (i : Fin k) : tsupport (u i) ∪ A i ⊆ U i :=
    support_band_subset_cut_neighborhood Γ (F i) (z i) T (u i) (A i)
      (fun p hp => ((hstate i).2.2.2.2.2.2.2 p hp).1)
  let V := fun i => ambientMap Γ (F i) (z i) '' U i
  have hV (i : Fin k) : IsOpen (V i) := cutCoverHomeomorph_target_open Γ (F i) (z i) (U i) (hU i)
  let iso := fun i => cutCoverHomeomorph Γ (F i) (z i) (U i) (hU i) (hinj i)
  let f := fun i => transport (iso i) (fun x : U i => u i x.val)
  let g := fun i => transport (iso i) (fun x : U i => v i x.val)
  choose hF hL hTrans using fun i => literal_cut_raw_trial_transport Γ (F i) (z i) (U i) (hU i) (hinj i)
    (u i) (v i) (hu i) (hv i) (hstate i).1
    (subset_union_left.trans (hContain i)) (hstate i).2.1 (β i)
  let B := fun i => ambientMap Γ (F i) (z i) '' A i
  have hAU (i : Fin k) : A i ⊆ U i := subset_union_right.trans (hContain i)
  have hArea (i : Fin k) :
      ActualPDE.surfaceArea Γ (B i) = ActualPDE.surfaceArea (pieceGroup Γ (F i) (z i)) (A i) :=
    cutCover_area_image Γ (F i) (z i) (A i) (hA i) ((hinj i).mono (hAU i))
  have hB (i : Fin k) : MeasurableSet (B i) := by
    have he := cut_transportedSet_eq_image Γ (F i) (z i) (U i) (hU i) (hinj i) (A i) (hAU i)
    change MeasurableSet (ambientMap Γ (F i) (z i) '' A i)
    exact he ▸ transportedSet_measurable (hU i) (hV i) (iso i) (A i) (hA i)
  have hfinB (i : Fin k) : ActualPDE.surfaceArea Γ (B i) ≠ ⊤ := (hArea i) ▸ hfin i
  have hPos (i : Fin k) : 0 < ActualPDE.surfaceArea Γ (B i) :=
    (hArea i).symm ▸ (hstate i).2.2.2.1
  let obs := fun i => normalizedObservationL2 Γ (B i) (hB i) (hfinB i)
  let f₀ := fun i => (hF i).2.toLp (f i)
  let g₀ := fun i => (hL i).toLp (g i)
  have hNorm (i : Fin k) : 1 ≤ ‖f₀ i‖ := by
    have hDiag : inner ℂ (obs i) (f₀ i) = 1 :=
      (literal_cut_observation_eq Γ (F i) (z i) (U i) (hU i) (hinj i)
        (A i) (hA i) (hAU i) (hfin i) (hB i) (hfinB i) (u i) (hu i).2 (hF i).2).trans
        (hstate i).2.2.2.2.1
    have he := norm_inner_le_norm (𝕜 := ℂ) (obs i) (f₀ i)
    rw [hDiag, norm_one, normalizedObservationL2_norm Γ (B i) (hB i) (hfinB i) (hPos i), one_mul] at he
    exact he
  have hRayleigh (i : Fin k) : (inner ℂ (f₀ i) (g₀ i)).re ≤ t * ‖f₀ i‖ ^ 2 := by
    let r := g₀ i - (β i : ℂ) • f₀ i
    have hr : ‖r‖ ≤ ζ := (hTrans i).2.2.2.1.trans_le (hstate i).2.2.2.2.2.1.le
    have hsum : g₀ i = r + (β i : ℂ) • f₀ i := by dsimp only [r]; abel
    have hres : (inner ℂ (f₀ i) r).re ≤ ‖f₀ i‖ * ζ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm (𝕜 := ℂ) (f₀ i) r).trans
        (mul_le_mul_of_nonneg_left hr (norm_nonneg _)))
    have hScale : ‖f₀ i‖ * ζ ≤ ζ * ‖f₀ i‖ ^ 2 := by
      rw [mul_comm ‖f₀ i‖]
      apply mul_le_mul_of_nonneg_left _ hζ
      nlinarith only [hNorm i, mul_nonneg (norm_nonneg (f₀ i)) (sub_nonneg.mpr (hNorm i))]
    have hSelf : (inner ℂ (f₀ i) (f₀ i)).re = ‖f₀ i‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (f₀ i)
    rw [hsum, inner_add_right, Complex.add_re, inner_smul_right,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hSelf]
    calc
      _ ≤ ζ * ‖f₀ i‖ ^ 2 + β i * ‖f₀ i‖ ^ 2 := add_le_add (hres.trans hScale) le_rfl
      _ = (β i + ζ) * ‖f₀ i‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hβ i) (sq_nonneg _)
  rw [← point_spectral_prefix_eq Γ hG t ht4]
  apply disjoint_actual_trial_count Γ hG hnc t ht ht4 f g (fun i => (hF i).2) hL
    (fun i => ?_) (fun i => ?_) hRayleigh
  · intro i j hne
    exact (hdis hne).mono (hTrans i).2.2.2.2 (hTrans j).2.2.2.2
  · intro i
    exact actual_companion_tsupport_subset Γ (f i) (g i) (hTrans i).2.1
  · rw [ActualOperator.laplacian_graph]
    exact (hTrans i).2.2.1
  · intro hz
    have hle := hNorm i
    change 1 ≤ ‖(hF i).2.toLp (f i)‖ at hle
    rw [hz, norm_zero] at hle
    norm_num at hle

end WP.V5.Stage1.FixedEnergy
