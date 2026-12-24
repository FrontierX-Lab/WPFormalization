import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Papers.WP.Proof.Spectral.CriticalMatching.PartialEigenspaceOrthogonality
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements
import Papers.WP.Proof.Spectral.V5LowEnergyCarrier
import Papers.WP.Proof.Spectral.ModelSpectrum.CriticalActualGap

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalMatching
open Set MeasureTheory
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- Literal positive `(0,t]` spectral subspace inside the original subquarter
carrier. No enumeration or completeness/matching conclusion is a field. -/
def actualWindowSpace (t : ℝ) : Submodule ℂ (ActualPDE.L2Space Γ) :=
  ⨆ e : {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t},
    eigenspace (ActualOperator.laplacian Γ hG) e.val.val

def actualWindowEnergies (t : ℝ) : Set ActualOperator.LowEnergy :=
  {e | 0 < e.val ∧ e.val ≤ t ∧ IsEigenvalue (ActualOperator.laplacian Γ hG) e.val}

theorem eigenspace_le_actualWindowSpace (t : ℝ) (e : ActualOperator.LowEnergy)
    (hp : 0 < e.val) (ht : e.val ≤ t) :
    eigenspace (ActualOperator.laplacian Γ hG) e.val ≤ actualWindowSpace Γ hG t :=
  le_iSup (fun d : {e : ActualOperator.LowEnergy // 0 < e.val ∧ e.val ≤ t} =>
    eigenspace (ActualOperator.laplacian Γ hG) d.val.val) ⟨e,hp,ht⟩

theorem actualWindowSpace_eq_finset_sup (t : ℝ) (s : Finset ActualOperator.LowEnergy)
    (hs : ∀ e, e ∈ s ↔ e ∈ actualWindowEnergies Γ hG t) :
    actualWindowSpace Γ hG t =
      s.sup (fun e => eigenspace (ActualOperator.laplacian Γ hG) e.val) := by
  classical
  apply le_antisymm
  · refine iSup_le fun e => ?_
    by_cases he : IsEigenvalue (ActualOperator.laplacian Γ hG) e.val.val
    · exact Finset.le_sup (f := fun d : ActualOperator.LowEnergy =>
        eigenspace (ActualOperator.laplacian Γ hG) d.val)
        ((hs e.val).mpr ⟨e.property.1,e.property.2,he⟩)
    · have hb : eigenspace (ActualOperator.laplacian Γ hG) e.val.val = ⊥ := by
        by_contra hn
        exact he hn
      rw [hb]
      exact bot_le
  · apply Finset.sup_le
    intro e he
    obtain ⟨hp,ht,_⟩ := (hs e).mp he
    exact eigenspace_le_actualWindowSpace Γ hG t e hp ht

/-- The sum identity is on the literal measure, including full multiplicity. -/
theorem actualLowMeasure_window_finset_sum (t : ℝ) (s : Finset ActualOperator.LowEnergy)
    (hs : ∀ e, e ∈ s ↔ e ∈ actualWindowEnergies Γ hG t) :
    ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} =
      ∑ e ∈ s, extendedDimension (eigenspace (ActualOperator.laplacian Γ hG) e.val) := by
  classical
  have hB : MeasurableSet {e : ActualOperator.LowEnergy | e.val ≤ t} :=
    measurableSet_le measurable_subtype_coe measurable_const
  rw [ActualOperator.lowEnergyMeasure,Measure.sum_apply _ hB]
  refine (tsum_eq_sum (s := s) fun e he => ?_).trans ?_
  · by_cases hp : 0 < e.val
    · by_cases ht : e.val ≤ t
      · have hn : ¬IsEigenvalue (ActualOperator.laplacian Γ hG) e.val := by
          intro hi
          exact he ((hs e).mpr ⟨hp,ht,hi⟩)
        rw [ite_eq_left hp,multiplicity_eq_zero_of_not_eigenvalue _ _ hn]
        simp
      · simp [hp,Measure.smul_apply,ht]
    · simp [hp]
  · apply Finset.sum_congr rfl
    intro e he
    obtain ⟨hp,ht,_⟩ := (hs e).mp he
    simp [hp,Measure.smul_apply,ht,PartialSpectral.multiplicity]

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

theorem actualWindowEnergies_finite (t : ℝ) : (actualWindowEnergies Γ hG t).Finite := by
  have hf := ActualOperator.finite_area_subquarter_finite Γ hG
  have hi : Set.InjOn (fun e : ActualOperator.LowEnergy => e.val)
      ((fun e : ActualOperator.LowEnergy => e.val) ⁻¹'
        {lam : ℝ | 0 < lam ∧ lam < 1/4 ∧ IsEigenvalue (ActualOperator.laplacian Γ hG) lam}) :=
    Subtype.val_injective.injOn
  exact (hf.preimage hi).subset (by intro e he; exact ⟨he.1,e.property.2,he.2.2⟩)

theorem actualWindowSpace_finite (t : ℝ) : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := by
  classical
  let hf := actualWindowEnergies_finite Γ hG t
  let s := hf.toFinset
  have hs : ∀ e, e ∈ s ↔ e ∈ actualWindowEnergies Γ hG t := fun e => hf.mem_toFinset
  let : ∀ e : ActualOperator.LowEnergy,
      FiniteDimensional ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
    fun e => ActualOperator.finite_area_eigenspaces Γ hG e.val
  rw [actualWindowSpace_eq_finset_sup Γ hG t s hs]
  infer_instance

/-- Exact `N_X(t)=dim E` for the same actual operator, not an Option list.
At source thresholds `0<t<1/4` this is precisely the original `(0,t]` count.
Zero and the quarter endpoint remain excluded by the original measure. -/
theorem actualLowMeasure_window_eq_finrank (t : ℝ) :
    ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} =
      (Module.finrank ℂ (actualWindowSpace Γ hG t) : ℝ≥0∞) := by
  classical
  let hf := actualWindowEnergies_finite Γ hG t
  let s := hf.toFinset
  have hs : ∀ e, e ∈ s ↔ e ∈ actualWindowEnergies Γ hG t := fun e => hf.mem_toFinset
  let : ∀ e : ActualOperator.LowEnergy,
      FiniteDimensional ℂ (eigenspace (ActualOperator.laplacian Γ hG) e.val) :=
    fun e => ActualOperator.finite_area_eigenspaces Γ hG e.val
  have hself := ActualOperator.laplacian_selfAdjoint Γ hG
  have hformal := (ActualOperator.laplacian Γ hG).adjoint_isFormalAdjoint hself.dense_domain
  rw [LinearPMap.isSelfAdjoint_def] at hself
  rw [hself] at hformal
  have ho : Pairwise fun e f : ActualOperator.LowEnergy =>
      Submodule.IsOrtho (eigenspace (ActualOperator.laplacian Γ hG) e.val)
        (eigenspace (ActualOperator.laplacian Γ hG) f.val) := by
    intro e f hef
    exact partial_eigenspaces_orthogonal _ hformal e.val f.val
      (fun h => hef (Subtype.ext h))
  rw [actualLowMeasure_window_finset_sum Γ hG t s hs,
    actualWindowSpace_eq_finset_sup Γ hG t s hs,
    finrank_finset_sup_of_pairwise_orthogonal s _ ho]
  simp only [extendedDimension_eq_finrank,Nat.cast_sum]

theorem actualLowMeasure_window_lt_top (t : ℝ) :
    ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} < ⊤ := by
  rw [actualLowMeasure_window_eq_finrank Γ hG t]
  exact ENNReal.natCast_lt_top _

/-- Actual projected independent states really count as positive eigenmodes.
The source must still construct those states and establish their spectral
localization; no min--max or trial-state error is assumed to be proved here. -/
theorem actual_window_count_ge_independent_states (t : ℝ) {k : ℕ}
    (v : Fin k → ActualPDE.L2Space Γ) (hv : LinearIndependent ℂ v)
    (hmem : ∀ i, v i ∈ actualWindowSpace Γ hG t) :
    (k : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure Γ hG {e | e.val ≤ t} := by
  let : FiniteDimensional ℂ (actualWindowSpace Γ hG t) := actualWindowSpace_finite Γ hG t
  let w : Fin k → actualWindowSpace Γ hG t := fun i => ⟨v i,hmem i⟩
  have hw : LinearIndependent ℂ w := hv.of_comp (actualWindowSpace Γ hG t).subtype
  have hc : k ≤ Module.finrank ℂ (actualWindowSpace Γ hG t) := by
    simpa only [Fintype.card_fin] using hw.fintype_card_le_finrank
  rw [actualLowMeasure_window_eq_finrank Γ hG t]
  exact_mod_cast hc

end WP.V5.Stage1.CriticalMatching
