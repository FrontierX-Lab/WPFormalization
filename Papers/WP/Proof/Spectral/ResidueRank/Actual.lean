import Papers.WP.Proof.Spectral.ResidueRank.Regularization
import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal

/-! SAME actual scattering determinant consumers of the OWN rank argument.
Only normal local simple-pole/Laurent or Gram data are premises. Their
classical production and physical eigenspace dictionary remain separate. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.ResidueRank
open Set Filter WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

/-- No pole-order/count hypothesis. The matrix is the SAME computed Phi
and the determinant is the SAME computed phi of the normal actual E. -/
theorem actual_scattering_determinant_pole_order_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (_hE : EisensteinIdentification Γ C E)
    (R : Matrix (Fin C.count) (Fin C.count) ℂ)
    (H : ℂ→Matrix (Fin C.count) (Fin C.count) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hLaurent : scatteringMatrix Γ C E=ᶠ[𝓝[≠] s0]
      (fun s=>H s+(s-s0)⁻¹ • R)) :
    MeromorphicAt (scatteringDeterminant Γ C E) s0 ∧
      ((-(R.rank : ℤ)) : WithTop ℤ)≤ meromorphicOrderAt (scatteringDeterminant Γ C E) s0 := by
  unfold scatteringDeterminant
  exact determinant_pole_order_le_rank C.count (scatteringMatrix Γ C E) H R s0 hH hLaurent

/-- A residue given by the ordinary Fourier-coefficient Gram datum yields
pole order<=the number of those coefficients. The OWN determinant estimate
is proved; no eigenspace, residue or pole-list producer is asserted here.
All s0, including the constant-mode pole at1, are retained. -/
theorem actual_scattering_gram_pole_order_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (_hE : EisensteinIdentification Γ C E)
    (q : ℕ) (B : Matrix (Fin C.count) (Fin q) ℂ) (alpha : ℂ)
    (H : ℂ→Matrix (Fin C.count) (Fin C.count) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hLaurent : scatteringMatrix Γ C E=ᶠ[𝓝[≠] s0]
      (fun s=>H s+(s-s0)⁻¹ • (alpha • (B*B.conjTranspose)))) :
    MeromorphicAt (scatteringDeterminant Γ C E) s0 ∧
      ((-(q : ℤ)) : WithTop ℤ)≤ meromorphicOrderAt (scatteringDeterminant Γ C E) s0 := by
  have hF : scatteringMatrix Γ C E=ᶠ[𝓝[≠] s0]
      (fun s=>H s+(s-s0)⁻¹ • ((alpha • B)*B.conjTranspose)) := by
    simpa only [Matrix.smul_mul] using hLaurent
  unfold scatteringDeterminant
  exact determinant_pole_order_le_factor_dimension C.count q (scatteringMatrix Γ C E) H
      (alpha • B) B.conjTranspose s0 hH hF

/-- Natural pole multiplicity, when read from the SAME actual divisor,
is bounded by the computed residue rank. The equality hk is the pole-order
dictionary, not the desired multiplicity inequality. -/
theorem actual_scattering_pole_multiplicity_le_rank
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hE : EisensteinIdentification Γ C E)
    (R : Matrix (Fin C.count) (Fin C.count) ℂ)
    (H : ℂ→Matrix (Fin C.count) (Fin C.count) ℂ) (s0 : ℂ)
    (hH : ∀i j,AnalyticAt ℂ (fun s=>H s i j) s0)
    (hLaurent : scatteringMatrix Γ C E=ᶠ[𝓝[≠] s0]
      (fun s=>H s+(s-s0)⁻¹ • R)) (k : ℕ)
    (hk : meromorphicOrderAt (scatteringDeterminant Γ C E) s0=((-(k : ℤ)) : WithTop ℤ)) :
    k≤R.rank := by
  have hb:=(actual_scattering_determinant_pole_order_bound Γ C E hE R H s0 hH hLaurent).2
  rw [hk] at hb
  have hi : -(R.rank : ℤ)≤-(k : ℤ) := WithTop.coe_le_coe.mp hb
  exact_mod_cast neg_le_neg_iff.mp hi

end WP.V5.Stage1.ResidueRank
