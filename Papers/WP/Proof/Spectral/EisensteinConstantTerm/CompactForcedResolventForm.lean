import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactForcedResolventTail
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.RightEisensteinForm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompleteFormResidual

/-! Subtracting the original outgoing cusp modes places a compact-source
resolvent in the same complete zero-mean form used for the Eisenstein waves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane BigOperators InnerProductSpace ContDiff ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero WP.V5.Spectral.FunnelModes
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

/-- On the nonreal right side, the actual original resolvent of each
compact source decomposes into a finite outgoing term and a completed
zero-mean form vector with the exact original residual. -/
theorem original_compact_forced_right_complete_form
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (g : Q → ℂ) (hg : ActualPDE.IsSmoothSquareIntegrable Γ g)
    (s : ℂ) (hs : 1/2 < s.re) (hIm : s.im ≠ 0)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (hOut : ∀ i : Fin C.count, ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      g (OrbitSurface.projection Γ (C.scaling i • logarithmicCuspPoint Y hY (r,t)))=0)
    (F : Fin C.count → V)
    (hF : ∀ i, (F i : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i (1-s) T) :
    let A := laplacian Γ hG
    let U := partialResolvent A (s*(1-s)) (hg.2.toLp g)
    ∃ (β : Fin C.count → ℂ) (x : originalZeroMeanAtlasForm Γ C hArea Y hDeep),
      (∀ y : D, originalCompleteFormResidual Γ (s*(1-s)) y
        ((x : D),-(hg.2.toLp g)+∑ i,β i • F i)=0) ∧
      ((J (x : D) : V) : Q→ℂ) =ᵐ[μ]
        ((U : Q→ℂ)-∑ i,β i • originalIncomingCuspWave Γ C i (1-s) T) := by
  classical
  dsimp only
  let A := laplacian Γ hG
  let z := s*(1-s)
  let U := partialResolvent A z (hg.2.toLp g)
  let b (i : Fin C.count) := originalIncomingCuspWave Γ C i (1-s) T
  have hLow (i : Fin C.count) : C.height i<Y := (hT i).trans_le (by linarith)
  have hInj (i : Fin C.count) := original_atlas_strip_injOn Γ C i (hLow i).le
  obtain ⟨u,B,hu,hU,hE,hB⟩ := original_compact_forced_resolvent_has_outgoing_modes Γ C
    hG g hg s hs hIm Y hY hOut hInj
  have hClass : hu.2.toLp u = U := Lp.ext (hu.2.coeFn_toLp.trans hU)
  let P₀ : ℂ := (Y : ℂ)^(1-s)
  have hP₀ : P₀ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))
  let β (i : Fin C.count) := B i/P₀
  have hMode (i : Fin C.count) (r : ℝ) (hr : 0 < r) :
      WP.V5.Stage1.FermiCollar.actualRadialCoefficient
        (actualLogCuspPullback Γ u (C.scaling i) Y hY) 0 r =
          β i*(P₀*Complex.exp ((1-s)*(r : ℂ))) := by
    rw [hB i r hr,←mul_assoc,div_mul_cancel₀ _ hP₀]
  have hMeans := original_right_outgoing_modes_subtracted_hasZeroTailMeans Γ C u
    (continuous_of_zeroExtendedLift_continuousOn Γ hu.1.continuousOn) s hY hLow hT hYT β hMode
  let w := u-∑ i,β i • b i
  let d := z • u + g
  have hd : MemLp d 2 μ := (hu.2.const_smul z).add hg.2
  have hUgraph : (U,z • U+hg.2.toLp g) ∈ A.graph := by
    have he := actual_smooth_pair_mem_closed_laplacian_graph Γ hG u d hu hd (fun p => hE p)
    have hD : hd.toLp d = z • U+hg.2.toLp g := by
      rw [MemLp.toLp_add (hu.2.const_smul z) hg.2,MemLp.toLp_const_smul z hu.2,hClass]
    rwa [hClass,hD] at he
  have hOpp : (1-s).re<1/2 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hz : (1-s)*(1-(1-s)) = z := by unfold z; ring
  have hOutGraph (i : Fin C.count) := original_outgoing_cusp_profile_closed_graph Γ C i hG
    (1-s) hOpp (hT i) (F i) (hF i)
  choose hb hBg using hOutGraph
  let M (i : Fin C.count) := (hb i).toLp (b i)
  have hGout (i : Fin C.count) : (M i,z • M i+F i) ∈ A.graph := by
    simpa only [hz] using hBg i
  obtain ⟨hBsum,hBclass⟩ := toLp_original_finite_mode_sum Γ C b hb β
  let hw : MemLp w 2 μ := hu.2.sub hBsum
  have hwClass : hw.toLp w=U-∑ i,β i • M i := by
    rw [MemLp.toLp_sub hu.2 hBsum,hClass,hBclass]
  let G i : V × V := β i • (M i,z • M i+F i)
  have hGsum : (∑ i,G i) ∈ A.graph := A.graph.sum_mem (fun i _ => A.graph.smul_mem _ (hGout i))
  have hwGraph : (hw.toLp w,z • hw.toLp w+hg.2.toLp g-∑ i,β i • F i) ∈ A.graph := by
    have h := A.graph.sub_mem hUgraph hGsum
    have hS : (U,z • U+hg.2.toLp g)-(∑ i,G i) =
        (hw.toLp w,z • hw.toLp w+hg.2.toLp g-∑ i,β i • F i) := by
      apply Prod.ext
      · simp [G,hwClass,Prod.fst_sum]
      · simp only [Prod.snd_sub,Prod.snd_sum,G,Prod.smul_snd,hwClass,smul_sub,Finset.smul_sum,
          smul_add,Finset.sum_add_distrib]
        simp only [smul_comm (β _) z]
        abel
    exact hS ▸ h
  obtain ⟨x,hx,hTest⟩ := (original_graph_complete_form_representation Γ hG _ _).mp hwGraph
  have hDeep' : 1/(2*Real.sinh (1/4)) < (Y⁻¹)⁻¹ := by simpa only [inv_inv] using hDeep
  have hMean' := (mem_original_zero_mean_atlas_subspace_iff Γ C hArea Y⁻¹ hDeep' w hw).mpr hMeans
  have hxZero : x ∈ originalZeroMeanAtlasForm Γ C hArea Y hDeep := by
    change J x ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
    rw [hx]
    simpa only [inv_inv] using hMean'
  refine ⟨β,⟨x,hxZero⟩,?_ ,?_⟩
  · intro y
    have hy := hTest y
    rw [inner_sub_right,inner_add_right,inner_smul_right,←hx] at hy
    rw [original_complete_form_residual_apply,inner_add_right,inner_neg_right,add_mul,one_mul]
    linear_combination hy
  · change (J x : Q→ℂ) =ᵐ[μ] ((U : Q→ℂ)-∑ i,β i • b i)
    rw [hx]
    exact hw.coeFn_toLp.trans (hU.sub (Filter.EventuallyEq.refl _ _))

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
