import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticPointwiseResolvent
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.NormalContinuationUniqueness
import Mathlib.Analysis.Convex.Basic

/-! Identification of the original pointwise normalization with the actual
smooth resolvent wave on the two nonreal parts of the right half-plane. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Filter Set MeasureTheory
open scoped ContDiff Topology MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (j : Fin C.count)

private theorem analytic_right_nonreal_neighborhood (s : ℂ) (hs : 1/2 < s.re) (hI : s.im ≠ 0) :
    ∃ (U : Set ℂ) (z₀ : ℂ), IsOpen U ∧ IsPreconnected U ∧ s ∈ U ∧ z₀ ∈ U ∧
      1 < z₀.re ∧ ∀ z ∈ U, 1/2 < z.re ∧ z.im ≠ 0 := by
  let ε : ℝ := if 0 < s.im then 1 else -1
  let l : ℂ →L[ℝ] ℝ := ε • Complex.imCLM
  let U : Set ℂ := {z | 1/2 < z.re} ∩ {z | 0 < l z}
  let z₀ := (2 : ℂ)+(ε : ℂ)*Complex.I
  have hE : ε*ε=1 := by by_cases h : 0 < s.im <;> simp [ε,h]
  have hl (z : ℂ) : l z = ε*z.im := rfl
  have hO : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const l.continuous)
  have hV : Convex ℝ U := by
    refine (convex_halfSpace_gt (f := fun z : ℂ => z.re) ?_ _).inter
      (convex_halfSpace_gt (f := l) ?_ _)
    · exact ⟨map_add Complex.reCLM,map_smul Complex.reCLM⟩
    · exact ⟨map_add l,map_smul l⟩
  have hsU : s ∈ U := by
    refine ⟨hs,?_⟩
    change 0<l s
    rw [hl]
    by_cases h : 0<s.im
    · simpa [ε,h] using h
    · have hn : s.im < 0 := lt_of_le_of_ne (le_of_not_gt h) hI
      simpa [ε,h] using hn
  have hzR : z₀.re=2 := by simp [z₀,Complex.mul_re]
  have hzI : z₀.im=ε := by simp [z₀,Complex.mul_im]
  have hzU : z₀ ∈ U := by
    refine ⟨?_,?_⟩
    · change (1/2 : ℝ)<z₀.re
      rw [hzR]
      norm_num
    · change 0<l z₀
      rw [hl,hzI,hE]
      norm_num
  refine ⟨U,z₀,hO,hV.isPreconnected,hsU,hzU,by rw [hzR]; norm_num,?_⟩
  intro z hz
  exact ⟨hz.1,fun hi => (not_lt_of_ge (show l z ≤ 0 by simp [hl,hi])) hz.2⟩

/-- The original pointwise normal identification equals the actual smooth
resolvent solution throughout the nonreal right half-plane. -/
theorem original_eisenstein_eq_actual_resolvent_wave
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (s : ℂ) (hs : 1/2 < s.re) (hI : s.im ≠ 0)
    {T : ℝ} (hT : C.height j < T)
    (u : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (huP : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (huL : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ)) :
    E j s = u := by
  funext p
  obtain ⟨e,hA,he⟩ := exists_analytic_actual_pointwise_resolvent_wave Γ C j hG hArea hT p
  obtain ⟨U,z₀,hU,hUC,hsU,h₀U,h₀R,hUR⟩ := analytic_right_nonreal_neighborhood s hs hI
  have hNear : ∀ᶠ z : ℂ in 𝓝 z₀, z ∈ U ∧ 1<z.re :=
    Filter.Eventually.and (hU.mem_nhds h₀U) ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds h₀R)
  have hIni : (fun z => E j z p) =ᶠ[𝓝 z₀] e := by
    filter_upwards [hNear] with z hz
    obtain ⟨w,hw,hwP,hwL⟩ := exists_actual_nonreal_resolvent_eisenstein_wave Γ C hG j z
      (hUR z hz.1).1 (hUR z hz.1).2 hT
    have h := actual_nonreal_resolvent_wave_eq_original_initial Γ C hG E hE hArea j z hz.2
      (hUR z hz.1).2 hT w hw hwP hwL
    exact (congrFun h p).symm.trans (he z (hUR z hz.1).1 (hUR z hz.1).2 w hw hwP hwL).symm
  have hEA : MeromorphicNFOn (fun z => E j z p) U := fun z _ => hE.2.1 j p (mem_univ z)
  have heA : MeromorphicNFOn e U := fun z hz => (hA z (hUR z hz).1 (hUR z hz).2).meromorphicNFAt
  exact (meromorphicNFOn_eqOn_of_eventuallyEq hEA heA hUC h₀U hIni hsU).trans (he s hs hI u hu huP huL)

/-- The original right-half-plane Eisenstein family has the native smooth
eigenfunction and square-integrable remainder properties. -/
theorem original_eisenstein_nonreal_right_smooth
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤) (s : ℂ) (hs : 1/2 < s.re) (hI : s.im ≠ 0)
    {T : ℝ} (hT : C.height j < T) :
    ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (E j s)) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ (E j s) z = s*(1-s)*E j s (OrbitSurface.projection Γ z)) ∧
      MemLp (E j s-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) := by
  obtain ⟨u,hu,huE,huL⟩ := exists_actual_nonreal_resolvent_eisenstein_wave Γ C hG j s hs hI hT
  rw [original_eisenstein_eq_actual_resolvent_wave Γ C j hG E hE hArea s hs hI hT u hu huE huL]
  exact ⟨hu,huE,huL⟩

#print axioms original_eisenstein_eq_actual_resolvent_wave
#print axioms original_eisenstein_nonreal_right_smooth

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
