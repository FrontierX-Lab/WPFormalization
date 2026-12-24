import Papers.WP.Proof.Spectral.EisensteinConstantTerm.AnalyticRightIdentification
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormOperator
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightZeroMeanAtlas

/-! On the nonreal right resolvent set the original Eisenstein wave, with
its two physical cusp modes removed, satisfies the full original form equation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ContDiff InnerProductSpace BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.FunnelModes WP.V5.Stage1.FermiCollar WP.V5.Stage1.DenseCuspZero
open ActualOperator PartialSpectral
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

private theorem original_right_eigenvalue_im_ne_zero (s : ℂ) (hRe : 1/2<s.re) (hIm : s.im≠0) :
    (s*(1-s)).im≠0 := by
  have h : (s*(1-s)).im = (1-2*s.re)*s.im := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  rw [h]
  exact mul_ne_zero (by linarith) hIm

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

theorem toLp_original_finite_mode_sum (b : Fin C.count → Q → ℂ)
    (hb : ∀ i, MemLp (b i) 2 μ) (β : Fin C.count → ℂ) :
    ∃ h : MemLp (∑ i, β i • b i) 2 μ,
      h.toLp _ = ∑ i,β i • (hb i).toLp (b i) := by
  let a (i : Fin C.count) := (hb i).const_smul (β i)
  have hS := memLp_finsetSum' Finset.univ (fun i _ => a i)
  refine ⟨hS,Lp.ext (hS.coeFn_toLp.trans ?_)⟩
  symm
  apply (Lp.coeFn_finsetSum Finset.univ (fun i => β i • (hb i).toLp (b i))).trans
  have hi (i : Fin C.count) : ((β i • (hb i).toLp (b i) : V) : Q → ℂ) =ᵐ[μ] β i • b i := by
    rw [←MemLp.toLp_const_smul]
    exact (a i).coeFn_toLp
  exact eventuallyEq_sum fun i _ => hi i

/-- Any actual smooth incoming wave with a square-integrable remainder has the
original completed form after subtracting its two literal cusp modes. -/
theorem original_right_smooth_wave_complete_form
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : μ univ ≠ ⊤)
    (j : Fin C.count) (s : ℂ) (hs : 1/2 < s.re) (hIm : s.im ≠ 0)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4)) < Y)
    (u : Q → ℂ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ u)
      UpperHalfPlane.upperHalfPlaneSet)
    (huP : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z =
      s*(1-s)*u (OrbitSurface.projection Γ z))
    (huL : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 μ)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i z, (F i z : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T) :
    ∃ (β : Fin C.count → ℂ) (x : originalZeroMeanAtlasForm Γ C hArea Y hDeep),
      ((J (x : D) : V) : Q → ℂ) =ᵐ[μ]
        (u-originalIncomingCuspWave Γ C j s T-∑ i, β i • originalIncomingCuspWave Γ C i (1-s) T) ∧
      ∀ y : D, ⟪y,(x : D)⟫_ℂ-(s*(1-s)+1)*⟪J y,J (x : D)⟫_ℂ =
        ⟪J y,-F j s-∑ i, β i • F i (1-s)⟫_ℂ := by
  classical
  let a := originalIncomingCuspWave Γ C j s T
  let b (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  have hLow (i : Fin C.count) : C.height i<Y := (hT i).trans_le (by linarith)
  have hResolvent : IsResolventAt A eigenvalue := actual_laplacian_has_nonreal_resolvent Γ hG eigenvalue
    (original_right_eigenvalue_im_ne_zero s hs hIm)
  have hRight (i : Fin C.count) := actual_normalized_incoming_constant_mode Γ C u i j s hs
    (hT j) hY (hLow i) hYT hu huP huL (original_atlas_strip_injOn Γ C i (hLow i).le)
  choose B hModes using hRight
  let β (i : Fin C.count) := B i/(Y : ℂ)^(1-s)
  have hYpow : (Y : ℂ)^(1-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff_of_exponent_ne_zero
      (show 1-s ≠ 0 from fun h => hIm (by simpa using congrArg Complex.im h)) |>.mpr
        (Complex.ofReal_ne_zero.mpr hY.ne')
  have hMode (i : Fin C.count) (r : ℝ) :
      actualRadialCoefficient (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
        (if i=j then (Y : ℂ)^s else 0)*Complex.exp (s*(r : ℂ)) +
          ((Y : ℂ)^(1-s)*β i)*Complex.exp ((1-s)*(r : ℂ)) := by
    rw [hModes i r]
    have hcancel : (Y : ℂ)^(1-s)*β i = B i := by
      dsimp [β]
      field_simp
    rw [hcancel]
  have hZero := original_right_wave_subtract_modes_hasZeroTailMeans Γ C u
    (continuous_of_zeroExtendedLift_continuousOn Γ hu.continuousOn) j s hY hLow hT hYT β hMode
  let U := huL.toLp (u-a)
  have hU : U = partialResolvent A eigenvalue (-F j s) := by
    rw [map_neg]
    exact actual_resolvent_remainder_eq_of_smooth Γ C j hG (hT j) s hResolvent (F j s) (hF j s)
      u hu huP huL
  obtain ⟨hp,hpE⟩ := partialResolvent_right A eigenvalue hResolvent (-F j s)
  have hUgraph : (U,eigenvalue • U-F j s) ∈ A.graph := by
    rw [hU]
    exact A.mem_graph_iff.mpr ⟨⟨_,hp⟩,rfl,by
      simpa only [sub_eq_add_neg,add_comm] using sub_eq_iff_eq_add.mp hpE⟩
  have hOpp : (1-s).re<1/2 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hEigen : (1-s)*(1-(1-s)) = eigenvalue := by unfold eigenvalue; ring
  have hOut (i : Fin C.count) := original_outgoing_cusp_profile_closed_graph Γ C i hG (1-s) hOpp
    (hT i) (F i (1-s)) (hF i (1-s))
  choose hb hBg using hOut
  let B (i : Fin C.count) := (hb i).toLp (b i)
  have hGout (i : Fin C.count) : (B i,eigenvalue • B i+F i (1-s)) ∈ A.graph := by
    simpa only [hEigen] using hBg i
  obtain ⟨hB,hBclass⟩ := toLp_original_finite_mode_sum Γ C b hb β
  let w := u-a-∑ i,β i • b i
  let hw : MemLp w 2 μ := huL.sub hB
  have hwclass : hw.toLp w = U-∑ i,β i • B i := by
    rw [MemLp.toLp_sub huL hB,hBclass]
  let G i : V×V := β i • (B i,eigenvalue • B i+F i (1-s))
  have hSum : (∑ i,G i) ∈ A.graph := A.graph.sum_mem (fun i _ => A.graph.smul_mem (β i) (hGout i))
  have hwG : (hw.toLp w,eigenvalue • hw.toLp w-F j s-∑ i,β i • F i (1-s)) ∈ A.graph := by
    have h := A.graph.sub_mem hUgraph hSum
    have hpairs : (U,eigenvalue • U-F j s) - (∑ i,G i) =
        (hw.toLp w,eigenvalue • hw.toLp w-F j s-∑ i,β i • F i (1-s)) := by
      apply Prod.ext
      · simp only [Prod.fst_sub,Prod.fst_sum,G,Prod.smul_fst,hwclass]
      · simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_sum,Prod.snd_sum,G,Prod.smul_fst,
        Prod.smul_snd,hwclass,smul_sub,Finset.smul_sum,smul_add,Finset.sum_add_distrib]
        have hSwap (i : Fin C.count) : β i • eigenvalue • B i = eigenvalue • β i • B i := smul_comm _ _ _
        simp only [hSwap]
        abel
    exact hpairs ▸ h
  obtain ⟨x,hMass,hForm⟩ := (original_graph_complete_form_representation Γ hG _ _).mp hwG
  have hx : x ∈ originalZeroMeanAtlasForm Γ C hArea Y hDeep := by
    change J x ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
    rw [hMass]
    have hDeep' : 1/(2*Real.sinh (1/4)) < (Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
    have h := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' w hw).mpr hZero
    simpa only [inv_inv] using h
  refine ⟨β,⟨x,hx⟩,?_,fun y => ?_⟩
  · change ((J x : V) : Q→ℂ) =ᵐ[μ] w
    rw [hMass]
    exact hw.coeFn_toLp
  · change ⟪y,x⟫_ℂ-(eigenvalue+1)*⟪J y,J x⟫_ℂ = ⟪J y,-F j s-∑ i,β i • F i (1-s)⟫_ℂ
    have h := hForm y
    rw [←hMass,inner_sub_right,inner_sub_right,inner_smul_right] at h
    rw [add_mul,one_mul,inner_sub_right,inner_neg_right]
    linear_combination h

/-- The outgoing coefficients of the original right Eisenstein function
admit a zero-mean remainder satisfying the equation against every completed
test on the same surface. -/
theorem original_right_eisenstein_complete_form
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hArea : μ univ ≠ ⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1/2 < s.re) (hIm : s.im ≠ 0)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4)) < Y)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i z, (F i z : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i z T) :
    ∃ (β : Fin C.count → ℂ) (x : originalZeroMeanAtlasForm Γ C hArea Y hDeep),
      ((J (x : D) : V) : Q → ℂ) =ᵐ[μ]
        (E j s-originalIncomingCuspWave Γ C j s T-∑ i, β i • originalIncomingCuspWave Γ C i (1-s) T) ∧
      ∀ y : D, ⟪y,(x : D)⟫_ℂ-(s*(1-s)+1)*⟪J y,J (x : D)⟫_ℂ =
        ⟪J y,-F j s-∑ i, β i • F i (1-s)⟫_ℂ := by
  obtain ⟨hu,huP,huL⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea
    s hs hIm (hT j)
  exact original_right_smooth_wave_complete_form Γ C hG hArea j s hs hIm hT hYT hY hDeep
    (E j s) hu huP huL F hF

#print axioms original_right_eisenstein_complete_form

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
