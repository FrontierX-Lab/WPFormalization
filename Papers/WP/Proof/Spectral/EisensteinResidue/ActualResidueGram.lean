import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalCuspForcePairing
import Papers.WP.Proof.Spectral.EisensteinResidue.ResidueHorocycleLimit
import Papers.WP.Proof.Spectral.EisensteinResidue.LiteralResidueScatteringGerm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualClassicalTargets

/-! The residue Gram for the prescribed Eisenstein functions and the exact
height-one scattering matrix follows from the native orthogonal projection
and the original width-one cusp pairing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

open Filter Set MeasureTheory Matrix
open scoped Topology MatrixGroups UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.ResidualClassicalProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "M" => Matrix (Fin C.count) (Fin C.count) ℂ

private theorem analytic_function_difference_scaling (f : ℂ→ℂ) (s₀ : ℂ) (hF : AnalyticAt ℂ f s₀) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g s₀ ∧ ∀ s, s≠s₀ → f s=(s-s₀)*g s+f s₀ := by
  obtain ⟨p,hp⟩ := hF
  refine ⟨dslope f s₀,⟨_,hp.has_fpower_series_dslope_fslope⟩,fun s hs => ?_⟩
  rw [dslope_of_ne _ hs,slope_def_field]
  field_simp [sub_ne_zero.mpr hs]
  ring

/-- The original width-one residue is the Hilbert Gram of the same
prescribed Eisenstein vectors on the original complete quotient. -/
theorem actual_eisenstein_residue_gram_native
    (E : Fin C.count → ℂ → Q → ℂ) (hG : GraphSingleValued (closedDifferentialGraph Γ)) :
    ClassicalActualResidueGramTarget Γ C E hG := by
  intro hE hArea σ hσ hσ₁
  change μ univ≠⊤ at hArea
  classical
  obtain ⟨T,hT,hCut⟩ := exists_native_cutoff_zero_on_height_one_periods Γ C hE
  obtain ⟨P,F,U,hSelf,hPr,hPfix,hF,hU,hU0,hUG,hNear,hLimit⟩ :=
    exists_actual_eisenstein_residue_graph_limit Γ C hG hArea E hE hT σ hσ hσ₁
  let w (j : Fin C.count) := (U j (σ:ℂ)).1
  have hu (j : Fin C.count) := actual_graph_pair_has_continuous_representative Γ hG (U j (σ:ℂ)) (hUG j)
  choose u hu huAe using hu
  have hModes (i j : Fin C.count) := exists_original_residue_horocycle_coefficient Γ C hG hArea E hE i j
    (hT j) (hCut i j) σ hσ (U j) (hU j) (u j) (hu j) (huAe j) (hUG j) (hNear j)
  choose g hga hgb hgr hgm using hModes
  have hReg (i j : Fin C.count) := exists_actual_height_one_scaled_residue_germ Γ C hG hArea E hE i j
    (hT j) (hCut i j) σ hσ (U j) (hU j) (hNear j)
  choose G hGa hGg using hReg
  have hGg0 (i j : Fin C.count) : G i j (σ:ℂ)=g i j (σ:ℂ) := by
    have h := real_axis_meromorphic_germ_eq_of_nonreal (G i j) (g i j) σ (hGa i j).meromorphicAt
      (hga i j).meromorphicAt (by
      filter_upwards [hGg i j,hgb i j] with s hs ha him
      exact hs.symm.trans (ha him))
    exact tendsto_nhds_unique_of_eventuallyEq (hGa i j).continuousAt.continuousWithinAt
      (hga i j).continuousAt.continuousWithinAt h
  have hDiff (i j : Fin C.count) := analytic_function_difference_scaling (G i j) (σ:ℂ) (hGa i j)
  choose H hH hD using hDiff
  let R : M := fun i j => g i j (σ:ℂ)
  let Hreg (s : ℂ) : M := fun i j => H i j s
  let d : ℂ := 2*(σ:ℂ)-1
  have hd : d≠0 := by
    intro he
    have h := congrArg Complex.re he
    simp [d,Complex.sub_re,Complex.mul_re] at h
    linarith
  have hw (j : Fin C.count) : w j∈eigenspace (laplacian Γ hG) (σ*(1-σ)) := by
    change (U j (σ:ℂ)).1∈eigenspace (laplacian Γ hG) (σ*(1-σ))
    rw [hU0]
    exact (eigenspace (laplacian Γ hG) (σ*(1-σ))).smul_mem _ (hPr _)
  have hPF (j : Fin C.count) : P (F j (σ:ℂ))=-d • w j := by
    change P (F j (σ:ℂ))=-d • (U j (σ:ℂ)).1
    rw [hU0,smul_smul]
    change P (F j (σ:ℂ))=(-d * -d⁻¹) • P (F j (σ:ℂ))
    rw [neg_mul_neg,mul_inv_cancel₀ hd,one_smul]
  refine ⟨w,R,Hreg,hw,hLimit,fun a b => ?_,fun i j => hH i j,?_⟩
  · have hPair := original_physical_cusp_force_inner Γ C a σ (hT a) (w b) (F a (σ:ℂ))
      (u b) (hu b) (huAe b) (hF a (σ:ℂ)).2 (g a b (σ:ℂ)) (hgm a b)
    have hP' := hSelf.isSymmetric (w b) (F a (σ:ℂ))
    change ⟪P (w b),F a (σ:ℂ)⟫_ℂ=⟪w b,P (F a (σ:ℂ))⟫_ℂ at hP'
    rw [hPfix _ (hw b),hPF,inner_smul_right] at hP'
    rw [hgr a b] at hPair
    have hdR : ((2*σ-1 : ℝ):ℂ)=d := by simp [d,Complex.ofReal_sub,Complex.ofReal_mul]
    rw [hdR] at hPair
    change g a b (σ:ℂ)=⟪w b,w a⟫_ℂ
    exact mul_left_cancel₀ (neg_ne_zero.mpr hd) (hPair.symm.trans hP')
  · have hAll : ∀ᶠ s in 𝓝[≠] (σ:ℂ), ∀ i j,
        (s-(σ:ℂ))*scatteringMatrix Γ C E s i j=G i j s :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hGg i j
    filter_upwards [hAll,self_mem_nhdsWithin] with s hs hne
    apply Matrix.ext
    intro i j
    change scatteringMatrix Γ C E s i j=H i j s+(s-(σ:ℂ))⁻¹*g i j (σ:ℂ)
    apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
    rw [hs i j,hD i j s hne,hGg0 i j,mul_add,←mul_assoc,mul_inv_cancel₀ (sub_ne_zero.mpr hne),one_mul]

#print axioms actual_eisenstein_residue_gram_native

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
