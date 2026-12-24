import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalCompactSpectralDecomposition
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEnergyMeasureTransport

/-! The actual Eisenstein coefficients of a compact source are continuous
in the original critical parameter and the summed mass is reflection
invariant almost everywhere. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate ENNReal BigOperators Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

/-- Sum over the literal original width-one Eisenstein parameters of
the squared compact-source coefficients. -/
def originalCompactEisensteinParameterMass
    (E : Fin C.count→ℂ→Q→ℂ) (g : Q→ℂ) (r : ℝ) : ℝ :=
  ∑ i, Complex.normSq (∫ p,conj (g p)*E i ((1/2:ℂ)+(r:ℂ)*Complex.I) p ∂μ)

/-- The same actual spectral coefficient mass is continuous and reflection
invariant away from a countable exceptional set of the original resolvent. -/
theorem original_compact_Eisenstein_parameter_mass_regular
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (g : Q→ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g) (hK : HasCompactSupport g) :
    Continuous (originalCompactEisensteinParameterMass Γ C E g) ∧
      ∀ᵐ r : ℝ, originalCompactEisensteinParameterMass Γ C E g (-r)=
        originalCompactEisensteinParameterMass Γ C E g r := by
  classical
  obtain ⟨T₀,hY₀,hT₀,hOut,hCut⟩ := exists_compact_source_cusp_cutoff Γ C g hK
  let T := T₀+1
  let Y := max (T+1) (1/(2*Real.sinh (1/4)))+1
  have hT : T₀<T := lt_add_one _
  have hYT : T+1≤Y := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hY : 0<Y := by dsimp only [T] at hYT; linarith
  have hDeep : 1/(2*Real.sinh (1/4))<Y := (le_max_right _ _).trans_lt (lt_add_one _)
  have hT' (i : Fin C.count) : C.height i<T := (hT₀ i).trans_lt hT
  have hCut' (i : Fin C.count) (s : ℂ) (p : Q) :
      conj (g p)*originalIncomingCuspWave Γ C i s T p=0 := by
    rcases hCut T hT i p with h | h
    · simp [h]
    · rw [h s,mul_zero]
  let b (r : ℝ) := (1/2:ℂ)+(r:ℂ)*Complex.I
  have hbC : Continuous b := continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hbRe (r : ℝ) : (b r).re=1/2 := by norm_num [b,Complex.add_re,Complex.mul_re]
  have hbIm (r : ℝ) : (b r).im=r := by norm_num [b,Complex.add_im,Complex.mul_im]
  have hbRef (r : ℝ) : 1-b r=b (-r) := by
    dsimp only [b]
    rw [Complex.ofReal_neg]
    ring
  have hbInj : Function.Injective b := fun r q h => by simpa only [hbIm] using congrArg Complex.im h
  constructor
  · unfold originalCompactEisensteinParameterMass
    apply continuous_finsetSum
    intro i _
    refine Complex.continuous_normSq.comp (continuous_iff_continuousAt.mpr fun r => ?_)
    have hA := (actual_eisenstein_compact_pairing_analyticAt_critical Γ C hG hArea E hE i
      hT' hYT hY hDeep g hg.2 hCut' (b r) (hbRe r)).1.continuousAt
    exact hA.comp_of_eq hbC.continuousAt rfl
  · obtain ⟨F,S,_,_,_,hSC,_,_,hJump⟩ := exists_original_compact_scalar_resolvent_jump Γ C hG
      hArea E hE g hg hY₀ hT₀ hT hYT hY hDeep hOut (hCut T hT)
    let D : Set ℝ := {0} ∪ b ⁻¹' S ∪ (fun r => b (-r)) ⁻¹' S
    have hD : D.Countable := ((countable_singleton _).union (hSC.preimage hbInj)).union
      (hSC.preimage (hbInj.comp neg_injective))
    have hAvoid : Dᶜ∈ae (volume : Measure ℝ) := by
      rw [mem_ae_iff,compl_compl]
      exact hD.measure_zero _
    filter_upwards [hAvoid] with r hr
    have hNZ : r≠0 := fun h => hr (Or.inl (Or.inl (mem_singleton_iff.mpr h)))
    have hPos : b r∉S := fun h => hr (Or.inl (Or.inr h))
    have hNeg : b (-r)∉S := fun h => hr (Or.inr h)
    have hPosIm : (b r).im≠0 := by simpa only [hbIm] using hNZ
    have hNegIm : (b (-r)).im≠0 := by simpa only [hbIm,neg_ne_zero] using hNZ
    have h₁ := hJump (b r) (hbRe r) hPosIm hPos (by rw [hbRef]; exact hNeg)
    have h₂ := hJump (b (-r)) (hbRe (-r)) hNegIm hNeg
      (by rw [hbRef,neg_neg]; exact hPos)
    have hEq := critical_reflected_jump_mass_eq F (b r) hPosIm
      (originalCompactEisensteinParameterMass Γ C E g r)
      (originalCompactEisensteinParameterMass Γ C E g (-r))
    apply Eq.symm
    apply hEq
    · simpa only [originalCompactEisensteinParameterMass,Complex.ofReal_sum,b] using h₁
    · rw [hbRef]
      simpa only [originalCompactEisensteinParameterMass,Complex.ofReal_sum,b] using h₂

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
