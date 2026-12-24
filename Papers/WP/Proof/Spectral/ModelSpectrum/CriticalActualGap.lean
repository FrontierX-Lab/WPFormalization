import Papers.WP.Proof.Spectral.Targets.CriticalTargets
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CriticalActualGap
open Set MeasureTheory Filter
open WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The literal low measure has exactly the full extended multiplicity at
every positive subquarter energy, and zero weight at zero. -/
theorem lowEnergyMeasure_singleton
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (e : ActualOperator.LowEnergy) :
    ActualOperator.lowEnergyMeasure Γ hG {e} =
      if 0 < e.val then PartialSpectral.multiplicity (ActualOperator.laplacian Γ hG) e.val else 0 := by
  classical
  unfold ActualOperator.lowEnergyMeasure
  rw [Measure.sum_apply _ (measurableSet_singleton e),tsum_eq_single e]
  · split_ifs <;> simp [Measure.smul_apply]
  · intro d hd
    split_ifs <;> simp [Measure.smul_apply,hd]

theorem multiplicity_pos_iff_eigenvalue
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (lam : ℝ) :
    0 < PartialSpectral.multiplicity (ActualOperator.laplacian Γ hG) lam ↔
      PartialSpectral.IsEigenvalue (ActualOperator.laplacian Γ hG) lam := by
  constructor
  · intro h
    by_contra hn
    rw [multiplicity_eq_zero_of_not_eigenvalue _ _ hn] at h
    exact (lt_irrefl _ h)
  · intro h
    exact lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 1)
      (one_le_extendedDimension_of_ne_bot _ h)

/-- Existing ordinary elliptic realization identifies the SAME actual closed
operator eigenspaces with the SAME quotient PDE; no eigenvalue list is chosen. -/
theorem eigenvalue_iff_pde
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) (lam : ℝ) :
    PartialSpectral.IsEigenvalue (ActualOperator.laplacian Γ hG) lam ↔
      ActualPDE.IsL2PdeEigenvalue Γ lam := by
  rw [ActualPDE.IsL2PdeEigenvalue,←ActualOperator.eigenspace_carrier_eq_pde Γ hG lam]
  constructor
  · exact exists_nonzero_mem _
  · rintro ⟨v,hv,hne⟩ hb
    apply hne
    have hv' : v ∈ PartialSpectral.eigenspace (ActualOperator.laplacian Γ hG) lam := hv
    rw [hb] at hv'
    change v=0 at hv'
    exact hv'

variable [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- Actual source-to-point-measure gap identification on the ENTIRE original
[0,1/4) carrier, with all positive multiplicities and the constant mode deleted.
Noncompactness is essential; closed surfaces are not silently capped. -/
theorem firstGap_actual_measure
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (C : CountingCertificate ActualOperator.LowEnergy (ActualOperator.lowEnergyMeasure Γ hG))
    (hnoncompact : ¬IsCompact (univ : Set (ActualPDE.Surface Γ))) :
    firstGap (packageMeasure _ (ActualOperator.lowEnergyMeasure Γ hG) C) =
      ActualOperator.spectralGap Γ hG := by
  have hs : {x : ℝ | ∃ e : ActualOperator.LowEnergy,
      x=e.val ∧ 0 < ActualOperator.lowEnergyMeasure Γ hG {e}} =
      {lam : ℝ | 0 < lam ∧ lam < 1/4 ∧ ActualPDE.IsL2PdeEigenvalue Γ lam} := by
    ext lam
    constructor
    · rintro ⟨e,rfl,he⟩
      have hp : 0 < e.val := by
        by_contra hn
        rw [lowEnergyMeasure_singleton,ite_eq_right hn] at he
        exact lt_irrefl _ he
      have hm : 0 < PartialSpectral.multiplicity (ActualOperator.laplacian Γ hG) e.val := by
        simpa only [lowEnergyMeasure_singleton,ite_eq_left hp] using he
      exact ⟨hp,e.property.2,(eigenvalue_iff_pde Γ hG e.val).mp
        ((multiplicity_pos_iff_eigenvalue Γ hG e.val).mp hm)⟩
    · rintro ⟨hp,hquarter,he⟩
      refine ⟨⟨lam,hp.le,hquarter⟩,rfl,?_⟩
      rw [lowEnergyMeasure_singleton,ite_eq_left hp]
      exact (multiplicity_pos_iff_eigenvalue Γ hG lam).mpr
        ((eigenvalue_iff_pde Γ hG lam).mpr he)
  change sInf ({(1/4 : ℝ)} ∪ {x : ℝ | ∃ e : ActualOperator.LowEnergy,
    x=e.val ∧ 0 < ActualOperator.lowEnergyMeasure Γ hG {e}}) = _
  rw [hs]
  exact (ActualOperator.finite_area_noncompact_gap Γ hG hnoncompact).1.symm

section SourceSequence
universe u v w
variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : WP.External.HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A}

/-- The original eventual geometry convention suffices. A closed finite
prefix is not required to satisfy a falsely capped spectral-gap identity. -/
theorem sourcePoint_firstGap_eq_gap_eventually
    (B : WP.V5.Local.Joint.SourceBundle A hc) (S : SourceSequence B)
    (C : ProcessCertificates B S) (hnoncompact : ActualNoncompactSequence B S) :
    ∀ᶠ i : ℕ in atTop, ∀ X : S.Space i,
      firstGap (sourcePoint B S C i X) = S.gap i X := by
  filter_upwards [hnoncompact] with i hi
  intro X
  exact firstGap_actual_measure ((S.family i).lift X).group ((S.family i).graph X)
    (C.counting i X) (hi X)

end SourceSequence

end WP.V5.Stage1.CriticalActualGap
