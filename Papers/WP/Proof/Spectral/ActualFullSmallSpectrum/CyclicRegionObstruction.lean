import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.GeneralizedNodalForm
import Papers.WP.Proof.Spectral.Classical.ActualAnnularDirichletQuarter
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.LiftLinearity

/-! The local quarter inequalities on a region with zero boundary values
sum to the obstruction for a partition by cyclic regions. -/

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped UpperHalfPlane MatrixGroups ContDiff ComplexConjugate

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Stage1.CyclicMetric
open WP.V5.Stage1.CriticalTrials

attribute [local instance] Classical.propDecidable

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem actual_graph_pairing_integrable
    (u g : ActualPDE.Surface Γ → ℂ) (hu : MemLp u 2 (ActualPDE.surfaceArea Γ))
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ)) :
    Integrable (fun p => conj (u p) * g p) (ActualPDE.surfaceArea Γ) := by
  apply (L2.integrable_inner (𝕜 := ℂ) (hu.toLp u) (hg.toLp g)).congr
  filter_upwards [MemLp.coeFn_toLp hu, MemLp.coeFn_toLp hg] with p huP hgP
  rw [huP, hgP]
  exact RCLike.inner_apply' (u p) (g p)

private theorem actual_positive_part_on_cyclic_region_quarter
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0) (D : Set (ActualPDE.Surface Γ)) (hD : IsOpen D)
    [PathConnectedSpace D]
    (hCl : closure D ∩ {p : ActualPDE.Surface Γ | 0 < (u p).re} ⊆ D)
    (x : ℍ) (hxD : OrbitSurface.projection Γ x ∈ D)
    (a : SL(2, ℝ)) (ha : componentGroup Γ D x = Subgroup.zpowers a) :
    let V := D ∩ {p : ActualPDE.Surface Γ | 0 < (u p).re}
    (1 / 4 : ℝ) * (∫ p in V, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤
      (∫ p in V, conj (u p) * g p ∂ActualPDE.surfaceArea Γ).re := by
  intro V
  obtain ⟨w, hw, hwK, _, _, hm, he⟩ :=
    actual_open_region_positive_graph_form_approximation Γ u g hu hg hGraph huReal D hD hCl
  have hV : MeasurableSet V := (hD.inter (isOpen_lt continuous_const (Complex.continuous_re.comp
    (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp)))))).measurableSet
  have hMass : (∫ p, ‖V.indicator u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) =
      ∫ p in V, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ := by
    rw [← integral_indicator hV]
    apply integral_congr_ae
    exact ae_of_all _ fun p => by by_cases hp : p ∈ V <;> simp [hp]
  rw [hMass] at hm
  apply le_of_tendsto_of_tendsto (hm.const_mul (1 / 4)) he
  exact Eventually.of_forall fun n =>
    actual_cyclic_region_compact_rayleigh_quarter Γ D hD x hxD a ha (w n) (hw n)
      (hwK n).1 (hwK n).2

/-- The original local energy pairing on a path-connected region has the
quarter lower bound when the boundary values are zero and the ambient
deck subgroup of the region is cyclic. -/
theorem actual_smooth_graph_on_cyclic_region_quarter
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0) (D : Set (ActualPDE.Surface Γ)) (hD : IsOpen D)
    [PathConnectedSpace D]
    (hBoundary : ∀ p ∈ closure D, p ∉ D → u p = 0)
    (x : ℍ) (hxD : OrbitSurface.projection Γ x ∈ D)
    (a : SL(2, ℝ)) (ha : componentGroup Γ D x = Subgroup.zpowers a) :
    (1 / 4 : ℝ) * (∫ p in D, ‖u p‖ ^ 2 ∂ActualPDE.surfaceArea Γ) ≤
      (∫ p in D, conj (u p) * g p ∂ActualPDE.surfaceArea Γ).re := by
  let μ := ActualPDE.surfaceArea Γ
  let P := D ∩ {p : ActualPDE.Surface Γ | 0 < (u p).re}
  let M := D ∩ {p : ActualPDE.Surface Γ | (u p).re < 0}
  have hP : IsOpen P := hD.inter (isOpen_lt continuous_const (Complex.continuous_re.comp
    (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp)))))
  have hM : IsOpen M := hD.inter (isOpen_lt (Complex.continuous_re.comp
    (actual_complex_surface_continuous Γ u (hu.1.of_le (by simp)))) continuous_const)
  have hClP : closure D ∩ {p | 0 < (u p).re} ⊆ D := by
    intro p hp
    by_contra h
    have hz := hBoundary p hp.1 h
    have hpPos : 0 < (u p).re := hp.2
    simp [hz] at hpPos
  have hp := actual_positive_part_on_cyclic_region_quarter Γ u g hu hg hGraph huReal D hD hClP x hxD a ha
  have huNeg : ActualPDE.IsSmoothSquareIntegrable Γ (-u) := by
    simpa only [neg_one_smul] using smoothSquareIntegrable_smul Γ (-1) u hu
  have hGraphNeg (z : ℍ) :
      ActualPDE.positiveHyperbolicExpression Γ (-u) z = (-g) (OrbitSurface.projection Γ z) := by
    rw [← neg_one_smul ℂ u, positiveHyperbolicExpression_smul Γ (-1) u hu z, hGraph,
      neg_one_smul, Pi.neg_apply]
  have hRealNeg (p : ActualPDE.Surface Γ) : ((-u) p).im = 0 := by simp [huReal]
  have hClM : closure D ∩ {p | 0 < ((-u) p).re} ⊆ D := by
    intro p hp
    by_contra h
    have hz := hBoundary p hp.1 h
    have hpPos : 0 < ((-u) p).re := hp.2
    simp [hz] at hpPos
  have hm := actual_positive_part_on_cyclic_region_quarter Γ (-u) (-g) huNeg hg.neg
    hGraphNeg hRealNeg D hD hClM x hxD a ha
  change (1 / 4 : ℝ) * (∫ p in P, ‖u p‖ ^ 2 ∂μ) ≤ (∫ p in P, conj (u p) * g p ∂μ).re at hp
  have hm' : (1 / 4 : ℝ) * (∫ p in M, ‖u p‖ ^ 2 ∂μ) ≤
      (∫ p in M, conj (u p) * g p ∂μ).re := by
    simpa only [P, M, Pi.neg_apply, Complex.neg_re, neg_pos, norm_neg, map_neg, neg_mul_neg] using hm
  have hPM : Disjoint P M := by
    apply Set.disjoint_left.mpr
    intro p hp hm
    have hpPos : 0 < (u p).re := hp.2
    have hmNeg : (u p).re < 0 := hm.2
    exact (not_lt_of_ge hpPos.le) hmNeg
  have hUnion : P ∪ M ⊆ D := union_subset inter_subset_left inter_subset_left
  have hZero (p : ActualPDE.Surface Γ) (hpD : p ∈ D) (hpPM : p ∉ P ∪ M) : u p = 0 := by
    apply Complex.ext
    · have hpos : ¬ 0 < (u p).re := fun h => hpPM (Or.inl ⟨hpD,h⟩)
      have hneg : ¬ (u p).re < 0 := fun h => hpPM (Or.inr ⟨hpD,h⟩)
      exact le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
    · exact huReal p
  have hMassI : Integrable (fun p => ‖u p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2
  have hPairI := actual_graph_pairing_integrable Γ u g hu.2 hg
  have hSum (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ActualPDE.Surface Γ → E) (hf : Integrable f μ)
      (hfZero : ∀ p, u p = 0 → f p = 0) :
      (∫ p in D, f p ∂μ) = (∫ p in P, f p ∂μ) + ∫ p in M, f p ∂μ := by
    have hI : (∫ p in P ∪ M, f p ∂μ) = ∫ p in D, f p ∂μ := by
      rw [← Measure.restrict_restrict_of_subset hUnion]
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      exact (ae_restrict_mem hD.measurableSet).mono fun p hp hpPM => hfZero p (hZero p hp hpPM)
    rw [← hI, setIntegral_union hPM hM.measurableSet hf.integrableOn hf.integrableOn]
  rw [hSum ℝ _ hMassI (fun p h => by simp [h]),
    hSum ℂ _ hPairI (fun p h => by simp [h]), Complex.add_re, mul_add]
  exact add_le_add hp hm'

/-- Strict subquarter energy forces a noncyclic region in any countable
disjoint open partition whose boundaries and complement carry only zeros
of the real graph section. -/
theorem actual_smooth_graph_strict_quarter_forces_noncyclic_region
    (u g : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hg : MemLp g 2 (ActualPDE.surfaceArea Γ))
    (hGraph : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = g (OrbitSurface.projection Γ z))
    (huReal : ∀ p, (u p).im = 0)
    (hRay : (inner ℂ (hu.2.toLp u) (hg.toLp g)).re < (1 / 4 : ℝ) * ‖hu.2.toLp u‖ ^ 2)
    {ι : Type*} [Countable ι] (D : ι → Set (ActualPDE.Surface Γ))
    (hD : ∀ i, IsOpen (D i)) (hPath : ∀ i, PathConnectedSpace (D i))
    (hPairwise : Pairwise (Disjoint on D))
    (hBoundary : ∀ i p, p ∈ closure (D i) → p ∉ D i → u p = 0)
    (hCover : ∀ p ∉ ⋃ i, D i, u p = 0) :
    ∃ i x, OrbitSurface.projection Γ x ∈ D i ∧
      ∀ a : SL(2, ℝ), componentGroup Γ (D i) x ≠ Subgroup.zpowers a := by
  by_contra! hCyclic
  let μ := ActualPDE.surfaceArea Γ
  let f (p : ActualPDE.Surface Γ) : ℝ := (conj (u p) * g p).re
  let m (p : ActualPDE.Surface Γ) : ℝ := (1 / 4 : ℝ) * ‖u p‖ ^ 2
  have hPairI := actual_graph_pairing_integrable Γ u g hu.2 hg
  have hf : Integrable f μ := Complex.reCLM.integrable_comp hPairI
  have hm : Integrable m μ :=
    ((memLp_two_iff_integrable_sq_norm hu.2.aestronglyMeasurable).mp hu.2).const_mul _
  have hLocal (i : ι) : (∫ p in D i, m p ∂μ) ≤ ∫ p in D i, f p ∂μ := by
    let := hPath i
    obtain ⟨p⟩ := PathConnectedSpace.nonempty (X := D i)
    obtain ⟨x, hx⟩ := OrbitSurface.projection_surjective Γ p.val
    have hxD : OrbitSurface.projection Γ x ∈ D i := hx.symm ▸ p.property
    obtain ⟨a, ha⟩ := hCyclic i x hxD
    rw [show (∫ p in D i, m p ∂μ) = (1 / 4 : ℝ) * (∫ p in D i, ‖u p‖ ^ 2 ∂μ) from integral_const_mul _ _,
      show (∫ p in D i, f p ∂μ) = (∫ p in D i, conj (u p) * g p ∂μ).re from integral_re hPairI.integrableOn]
    exact actual_smooth_graph_on_cyclic_region_quarter Γ u g hu hg hGraph huReal
      (D i) (hD i) (hBoundary i) x hxD a ha
  have hSum (b : ActualPDE.Surface Γ → ℝ) (hb : Integrable b μ)
      (hb0 : ∀ p, u p = 0 → b p = 0) :
      HasSum (fun i => ∫ p in D i, b p ∂μ) (∫ p, b p ∂μ) := by
    have h := hasSum_integral_iUnion (fun i => (hD i).measurableSet) hPairwise hb.integrableOn
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero
      (ae_of_all _ fun p hp => hb0 p (hCover p hp))] at h
    exact h
  have hF := hSum f hf (fun p h => by simp [f, h])
  have hM := hSum m hm (fun p h => by simp [m, h])
  have hTotal : (∫ p, m p ∂μ) ≤ ∫ p, f p ∂μ := by
    rw [← hM.tsum_eq, ← hF.tsum_eq]
    exact hM.summable.tsum_le_tsum hLocal hF.summable
  have hInner : (∫ p, conj (u p) * g p ∂μ) = inner ℂ (hu.2.toLp u) (hg.toLp g) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hu.2, MemLp.coeFn_toLp hg] with p huP hgP
    rw [huP, hgP]
    exact (RCLike.inner_apply' (u p) (g p)).symm
  have hRe : (∫ p, f p ∂μ) = (∫ p, conj (u p) * g p ∂μ).re := integral_re hPairI
  change (∫ p, (1 / 4 : ℝ) * ‖u p‖ ^ 2 ∂μ) ≤ ∫ p, f p ∂μ at hTotal
  rw [integral_const_mul, ← complexLp_norm_sq_eq_integral hu.2, hRe, hInner] at hTotal
  exact (not_lt_of_ge hTotal) hRay

end WP.V5.Spectral.Classical
