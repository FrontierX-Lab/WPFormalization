import Papers.WP.Proof.Spectral.EisensteinPhase.ActualRealPoleList
import Papers.WP.Proof.Spectral.EisensteinPhase.RightScatteringRegularity

/-! The exact actual pole list is complete on the right half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ResidualPoleProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)
  (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)

theorem exists_actual_scattering_right_pole_dictionary
    (hE : EisensteinIdentification Γ C E) (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ (M : ℕ) (p : Fin M→ℝ), (∀ j, (1/2:ℝ)<p j ∧ p j≤1) ∧
      actualPoleDictionary (scatteringDeterminant Γ C E) p := by
  classical
  obtain ⟨M,p,hp,hD⟩ := actual_scattering_real_divisor_native Γ C E hE hArea
  refine ⟨M,p,hp,fun z hz => ?_⟩
  by_cases hReal : z.im=0 ∧ Complex.re z≤1
  · have he : (z.re:ℂ)=z := Complex.ext (by simp) (by simpa only [Complex.ofReal_im] using hReal.1.symm)
    rw [←he]
    exact hD z.re hz hReal.2
  · have hReg : z.im≠0 ∨ 1<Complex.re z := by
      by_cases hIm : z.im=0
      · exact Or.inr (lt_of_not_ge fun h => hReal ⟨hIm,h⟩)
      · exact Or.inl hIm
    have ha := original_scattering_determinant_analyticAt_of_regular_right Γ C
      (ActualOperator.closedDifferentialGraph_singleValued Γ) hArea E hE z hz hReg
    have hp0 : poleMultiplicity p z=0 := by
      apply Finset.card_eq_zero.mpr
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro he
      refine hReal ⟨?_,?_⟩
      · simpa only [Complex.ofReal_im] using (congrArg Complex.im he).symm
      · rw [←he,Complex.ofReal_re]
        exact (hp j).2
    refine ⟨ha.meromorphicAt, ?_, fun h => (not_lt_of_ge ha.meromorphicOrderAt_nonneg h).elim⟩
    rw [hp0]
    constructor
    · intro h
      exact (not_lt_of_ge ha.meromorphicOrderAt_nonneg h).elim
    · exact fun h => (lt_irrefl 0 h).elim

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
