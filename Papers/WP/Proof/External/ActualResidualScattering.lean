import Papers.WP.Proof.Spectral.EisensteinPhase.ActualResidualDecomposition
import Papers.WP.Proof.Spectral.EisensteinResidue.ActualResidueGram
import Papers.WP.Proof.Spectral.ActualFullSmallSpectrum.Readout
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualClassicalTargets

/-! Exactly the three ordinary predicates authorized by Root receipt
0668f647a25d4de6fb19c3823580461a46cc16b8c3b196b317fb5c176bb91a2c.
No pole count, variation, mean, limit, genus decoder or Gauss--Bonnet
field is admitted here. Full provenance: reviews-prep/actual-residual-scattering.
Iwaniec evidence is indexed primary chapter text; its PDF/OCR limitation is
retained in that review and is not represented as a new formal proof. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.Classical
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open ResidualPoleProposal ResidualClassicalProposal

set_option warningAsError false in
/-- Hide--Thomas v2, Lemma 3.3 pp.15--16, Section 5 pp.32--33;
Iwaniec 2nd ed. pp.160--162, (11.7)--(11.9). Exact width-one actual phi. -/
theorem actual_residual_pole_decomposition
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) :
    ClassicalActualResidualPoleTarget Γ C E := by
  exact EisensteinPhase.actual_residual_pole_decomposition_native Γ C E

set_option warningAsError false in
/-- Iwaniec Chapter 6, Theorems 6.9--6.10 and the full Maass--Selberg
formula/proof pp.89--93. The two-residue coefficient and full cusp-tail
integral give the exact Gram scalar 1, with Mathlib's inner convention. -/
theorem actual_eisenstein_residue_gram
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ClassicalActualResidueGramTarget Γ C E hG := by
  exact EisensteinResidue.actual_eisenstein_residue_gram_native Γ C E hG

set_option warningAsError false in
/-- Otal--Rosas Theorem 2 p.3, full finite-area proof pp.8--9 and
Section 6, including zero and residual/parabolic union; closed Theorem 1.
The same complete graph/Friedrichs and real/complex eigenspace
identifications are the explicit ordinary realization composition. -/
theorem actual_full_small_point_count
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ClassicalActualSmallSpectrumTopologicalTarget Γ hG := by
  exact WP.V5.Spectral.Classical.actual_full_small_point_count_from_signed_cores Γ hG

end WP.V5.Stage1.RegularizedHeat.Classical
