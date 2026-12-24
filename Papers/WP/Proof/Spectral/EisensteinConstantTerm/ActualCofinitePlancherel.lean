import Papers.WP.Proof.Spectral.EisensteinConstantTerm.ActualEisensteinIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactFullLinePlancherel
import Papers.WP.Proof.Spectral.Cusps.CanonicalCofiniteAtlas

/-! The canonical cofinite cusp atlas carries the actual self-adjoint
Laplacian and its original normalized Plancherel measure. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open Set MeasureTheory
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal BigOperators InnerProductSpace
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The same canonical actual quotient provides the original normalized
Eisenstein family and the full compact-source Plancherel measure. -/
theorem exists_actual_cofinite_eisenstein_and_plancherel
    (hArea : OrbitSurface.area Γ univ ≠ ⊤) :
    let C := Cusps.canonicalCuspAtlas Γ hArea
    let hG := closedDifferentialGraph_singleValued Γ
    let A := laplacian Γ hG
    ∃ E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ,
      EisensteinIdentification Γ C E ∧ IsSelfAdjoint A ∧
      ∀ (g : ActualPDE.Surface Γ → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g),
        HasCompactSupport g →
        let v := hg.2.toLp g
        ∃ (ν : Measure ℝ) (B : Set ℝ) (w : B→ActualPDE.L2Space Γ),
          IsFiniteMeasure ν ∧ ν.real univ=‖v‖^2 ∧ B.Countable ∧
          (∀ z : ℂ, z.im≠0 →
            ⟪v,partialResolvent A z v⟫_ℂ=∫ t : ℝ, ((t:ℂ)-z)⁻¹ ∂ν) ∧
          (∀ x : B, w x∈eigenspace A x ∧ ∀ e∈eigenspace A x, ⟪e,v-w x⟫_ℂ=0) ∧
          ν = Measure.map criticalSpectralEnergy
              ((volume : Measure ℝ).withDensity
                (fun r => ENNReal.ofReal (originalCompactEisensteinParameterMass Γ C E g r/(4*Real.pi))))+
            Measure.sum (fun x : B => ENNReal.ofReal (‖w x‖^2) • Measure.dirac x.val) := by
  dsimp only
  let C := Cusps.canonicalCuspAtlas Γ hArea
  let hG := closedDifferentialGraph_singleValued Γ
  obtain ⟨E,hE⟩ := exists_actual_eisenstein_identification Γ C hArea
  exact ⟨E, hE, laplacian_selfAdjoint Γ hG, fun g hg hK =>
    exists_original_compact_full_line_plancherel_measure Γ C hG hArea E hE g hg hK⟩

#print axioms exists_actual_cofinite_eisenstein_and_plancherel

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
