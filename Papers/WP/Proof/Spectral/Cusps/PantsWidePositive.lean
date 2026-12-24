import Papers.WP.Proof.Spectral.Cusps.PantsSupportMinmax
import Papers.WP.Proof.Spectral.Cusps.PantsWideGeometry
import Papers.WP.Proof.Spectral.Cusps.PantsWideTrialSpaces

/-! Positive spectral counts throughout the full width-six short-pants range. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.ShortPantsResidual

open Set Function MeasureTheory
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open GlobalFactory MarkedCut RegionCompletion
open WP.V5.Task2.CriticalMoving PartialSpectral WP.V5.Stage1.FermiCollar.ApprovedClassical
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- The full span yields the positive spectral ranks through the printed threshold. -/
theorem pants_wide_positive_count {k : ℕ} (hk : 0 < k)
    (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (L : ℝ) (hp : 0 < L) (hShort : 6 * L < 1 / 4)
    (hLength : ∀ c ∈ F, Classes.length Δ c ≤ L)
    (hType : ∀ i, let Q := OriginalBD.borderedGeometry Δ F (z i) (hz i) hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i)))
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ)) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Δ hG {x | x.val ≤ 6 * L} := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := ⟨lt_top_iff_ne_top.mpr hf⟩
  obtain ⟨hnc, v, hv, hB, hA⟩ := pants_wide_geometry Δ hf F hs hd hk z hz hType hDisj
  obtain ⟨_, V, _, _, hFin, hDim, hVW, hPerp, hEnergy⟩ :=
    pants_wide_trial_spaces Δ hf F hs hd v hv L hp.le (by linarith) hLength hB hA
  have hGraph : ActualOperator.closedDifferentialGraph_singleValued Δ = hG :=
    Subsingleton.elim _ _
  rw [hGraph] at hPerp hEnergy
  have hEss : essentialRealSpectrum (ActualOperator.laplacian Δ hG) ∩ Iio (1 / 4 : ℝ) = ∅ := by
    rw [(ActualOperator.finite_area_noncompact_spectrum Δ hG hnc).2.1, Ici_inter_Iio, Ico_self]
  rw [WP.V5.Stage1.PointPrefix.actual_lowEnergy_prefix_eq_point Δ hG (6 * L) hShort]
  refine (by exact_mod_cast hDim : ((k - 1 : ℕ) : ℝ≥0∞) ≤ (Module.finrank ℂ V : ℝ≥0∞)).trans ?_
  exact actual_complete_form_minmax Δ hG (ActualOperator.laplacian_selfAdjoint Δ hG)
    (ActualOperator.laplacian_nonnegative Δ hG) (1 / 4) (by norm_num) hEss V hFin hPerp
    (6 * L) (by positivity) hShort (fun f hf => (hEnergy f (hVW hf)).1)

/-- One actual pants component suffices when it occupies at most half the total area. -/
theorem pants_single_positive_count (z : ℍ) (hz : z ∈ cutOpen Δ F)
    (L : ℝ) (hp : 0 < L) (hShort : 96 * L < 1 / 4)
    (hLength : ∀ c ∈ F, Classes.length Δ c ≤ L)
    (hType : let Q := OriginalBD.borderedGeometry Δ F z hz hf hs hd
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1)
    (ha : 4 * Real.pi ≤ (OrbitSurface.area Δ).real univ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ)) :
    1 ≤ ActualOperator.lowEnergyMeasure Δ hG {x | x.val ≤ 96 * L} := by
  let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := ⟨lt_top_iff_ne_top.mpr hf⟩
  obtain ⟨hnc, v, hv, hB, hA⟩ := pants_wide_geometry Δ hf F hs hd (k := 1) zero_lt_one
    (fun _ => z) (fun _ => hz) (fun _ => hType)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  obtain ⟨W, _, hW, hRank, _, _, _, _, hEnergy⟩ :=
    pants_wide_trial_spaces Δ hf F hs hd v hv L hp.le (by linarith) hLength hB hA
  have hGraph : ActualOperator.closedDifferentialGraph_singleValued Δ = hG :=
    Subsingleton.elim _ _
  rw [hGraph] at hEnergy
  let S := ⋃ i, componentImage Δ F (v i)
  have he : S = componentImage Δ F (v 0) := by
    apply Subset.antisymm
    · apply iUnion_subset
      intro i
      rw [Subsingleton.elim i (0 : Fin 1)]
    · exact subset_iUnion (fun i => componentImage Δ F (v i)) 0
  have hpos : 0 < (OrbitSurface.area Δ).real univ :=
    lt_of_lt_of_le (by positivity) ha
  have hsmall : 2 * (OrbitSurface.area Δ).real S ≤ (OrbitSurface.area Δ).real univ := by
    rw [he, measureReal_def, hA, ENNReal.toReal_ofReal (by positivity)]
    linarith
  exact pants_support_minmax Δ hG hnc W hW hRank S
    (isOpen_iUnion (fun i => componentImage_open Δ F (v i))).measurableSet
    hpos hsmall L hp hShort hEnergy

end WP.V5.Spectral.ShortPantsResidual
