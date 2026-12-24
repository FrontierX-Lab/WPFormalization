import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinRealBounds
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EndpointDeterminant

/-! The actual width-one trace determines the normalization of all zero
mode residues once the constant mode occurs in any Eisenstein residue. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.ResidueRank

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

set_option maxHeartbeats 600000 in
-- The normalized cusp incoming term and scattering residue are compared at the same height.
/-- On the same actual surface, the width-one Fourier trace and residue
Gram give the exact inverse-area normalization as soon as any residue
coefficient is nonzero. The alternative is that every residue vanishes. -/
theorem actual_width_one_residue_coefficients
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ∃ c : Fin C.count → ℂ,
      (∀ a, ∀ᵐ x ∂ActualPDE.surfaceArea Γ,
        Tendsto (fun s : ℂ => (s-1)*E a s x) (𝓝[≠] (1 : ℂ)) (𝓝 (c a))) ∧
      (∀ i a, Tendsto (fun s : ℂ => (s-1)*scatteringMatrix Γ C E s i a)
        (𝓝[≠] (1 : ℂ)) (𝓝 (c a))) ∧
      (((∀ a, c a = 0) ∧
        0 ≤ meromorphicOrderAt (scatteringDeterminant Γ C E) (1 : ℂ)) ∨
        (∀ a, c a = (((OrbitSurface.area Γ univ).toReal : ℂ)⁻¹))) := by
  obtain ⟨c,H,hRes,hH,hLaurent,_,_,_⟩ := actual_zero_scattering_bordered_residue Γ C E hE hf hG
  let A : ℂ := (OrbitSurface.area Γ univ).toReal
  let U : Matrix (Fin C.count) (Fin 1) ℂ := fun i _ => A*c i
  let V : Matrix (Fin 1) (Fin C.count) ℂ := fun _ j => star (c j)
  have hL : scatteringMatrix Γ C E =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => H s+(s-1)⁻¹ • (U*V)) :=
    hLaurent
  have hEntry (i a : Fin C.count) : (U*V) i a = A*c i*star (c a) := by
    rw [Matrix.mul_apply,Fin.sum_univ_one]
  have hMatrix (i a : Fin C.count) :
      Tendsto (fun s : ℂ => (s-1)*scatteringMatrix Γ C E s i a) (𝓝[≠] (1 : ℂ))
        (𝓝 (A*c i*star (c a))) := by
    have hS : Tendsto (fun s : ℂ => s-1) (𝓝[≠] (1 : ℂ)) (𝓝 0) := by
      have hCont : Continuous (fun s : ℂ => s-1) := by fun_prop
      simpa only [sub_self] using
        (hCont.continuousAt (x := (1 : ℂ))).tendsto.mono_left nhdsWithin_le_nhds
    have hH' : Tendsto (fun s : ℂ => H s i a) (𝓝[≠] (1 : ℂ)) (𝓝 (H 1 i a)) :=
      (hH i a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hLimit : Tendsto (fun s : ℂ => (s-1)*H s i a+A*c i*star (c a)) (𝓝[≠] (1 : ℂ))
        (𝓝 (A*c i*star (c a))) := by
      simpa only [zero_mul,zero_add] using
        (hS.mul hH').add (tendsto_const_nhds (x := A*c i*star (c a)))
    refine hLimit.congr' ?_
    filter_upwards [hL,self_mem_nhdsWithin] with s hs hne
    rw [hs]
    change _ = (s-1)*(H s i a+(s-1)⁻¹*(U*V) i a)
    rw [hEntry,mul_add,←mul_assoc (s-1),mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]
  have hCoeff (i a : Fin C.count) : c a = A*c i*star (c a) := by
    have hR := actual_scattering_endpoint_right_residue Γ C E hE hf hG i a (c a) (hRes a)
    have hL : Tendsto (fun t : ℝ => ((t : ℂ)-1)*scatteringMatrix Γ C E (t : ℂ) i a)
        (𝓝[>] (1 : ℝ)) (𝓝 (A*c i*star (c a))) := by
      simpa only [Function.comp_def] using (hMatrix i a).comp ofReal_tendsto_right_one
    exact tendsto_nhds_unique hR hL
  refine ⟨c,hRes,fun i a => ?_,?_⟩
  · rw [hCoeff i a]
    exact hMatrix i a
  by_cases hAll : ∀ a, c a = 0
  · left
    refine ⟨hAll,?_⟩
    have hZero : U = 0 := by
      ext i j
      change A*c i = 0
      rw [hAll i,mul_zero]
    have hfDet : scatteringDeterminant Γ C E =ᶠ[𝓝[≠] (1 : ℂ)] (fun s => (H s).det) := by
      filter_upwards [hL] with s hs
      change (scatteringMatrix Γ C E s).det = _
      rw [hs,hZero,Matrix.zero_mul,smul_zero,add_zero]
    rw [meromorphicOrderAt_congr hfDet]
    exact (determinant_analyticAt H 1 hH).meromorphicOrderAt_nonneg
  · right
    obtain ⟨a,ha⟩ := not_forall.mp hAll
    have hStarNe : star (c a) ≠ 0 := by
      intro h
      apply ha
      simpa only [star_star,star_zero] using congrArg star h
    have hA : A ≠ 0 := by
      intro h
      exact ha (by simpa only [h,zero_mul] using hCoeff a a)
    have hSame (i : Fin C.count) : c i = c a := by
      apply mul_left_cancel₀ hA
      apply mul_right_cancel₀ hStarNe
      exact (hCoeff i a).symm.trans (hCoeff a a)
    have hInv : A*star (c a) = 1 := by
      apply mul_left_cancel₀ ha
      calc
        c a*(A*star (c a)) = A*c a*star (c a) := by ring
        _ = c a*1 := by rw [mul_one]; exact (hCoeff a a).symm
    have hInv' : A*c a = 1 := by
      have hAstar : star A = A := by simp [A]
      simpa only [star_mul,hAstar,star_star,star_one,mul_comm (c a) A] using congrArg star hInv
    intro i
    calc
      c i = c a := hSame i
      _ = A⁻¹*(A*c a) := by rw [← mul_assoc,inv_mul_cancel₀ hA,one_mul]
      _ = A⁻¹ := by rw [hInv',mul_one]

set_option maxHeartbeats 600000 in
-- The endpoint pole uses the nonzero constant component of the same scattering family.
/-- At an actual listed pole at one, the source constant-mode
coefficient has the literal inverse-area value in every width-one entry. -/
theorem actual_width_one_residue_of_endpoint_pole
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hp : meromorphicOrderAt (scatteringDeterminant Γ C E) (1 : ℂ) < 0)
    (i a : Fin C.count) :
    Tendsto (fun s : ℂ => (s-1)*scatteringMatrix Γ C E s i a)
      (𝓝[≠] (1 : ℂ)) (𝓝 (((OrbitSurface.area Γ univ).toReal : ℂ)⁻¹)) := by
  obtain ⟨c,_,hMatrix,hEnd⟩ := actual_width_one_residue_coefficients Γ C E hE hf hG
  obtain ⟨_,hNo⟩ | hNorm := hEnd
  · exact (not_lt_of_ge hNo hp).elim
  · simpa only [hNorm a] using hMatrix i a

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
