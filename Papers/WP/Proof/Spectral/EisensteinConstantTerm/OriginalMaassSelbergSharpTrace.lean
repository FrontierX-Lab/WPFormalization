import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergRegularGraphGerm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMaassSelbergForceReadout
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalHardCuspNorm
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergCriticalTrace
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergBandContinuity
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing
import Papers.WP.Proof.Spectral.CriticalScattering.Ratio
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualSelbergHeatRealReduction

/-! The Maaß–Selberg relation on the literal hard truncation of the
original Eisenstein family, with the same scattering determinant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open Filter Set MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate InnerProductSpace Interval Matrix

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.CriticalScattering
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

private theorem maass_selberg_height_as_powers (s a b : ℂ) {y : ℝ} (hy : 0<y) :
    maassSelbergHeightWaves s a b y=a*(y:ℂ)^s+b*(y:ℂ)^(1-s) := by
  unfold maassSelbergHeightWaves complexLogHeightWave
  simp only [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
    ←Complex.ofReal_log hy.le]
  rw [mul_comm s,mul_comm (1-s)]

/-- At every nonzero critical height, the sum of the exact hard-truncated
norms has the logarithmic, determinant and genuine oscillatory terms. -/
theorem exists_original_maass_selberg_sharp_trace
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E) :
    ∃ T₀ : ℝ, 1≤T₀ ∧ (∀ i, C.height i<T₀) ∧
      ∀ T≥T₀, ∀ r : ℝ, r≠0 →
        let t := (1/2:ℂ)+(r:ℂ)*Complex.I
        let Φ := scatteringMatrix Γ C E
        (∀ j, MemLp (originalSharpEisenstein Γ C E j t T) 2 μ) ∧
        (↑(∑ j,∫ p,‖originalSharpEisenstein Γ C E j t T p‖^2 ∂μ : ℝ):ℂ) =
          2*(C.count:ℂ)*(Real.log T:ℂ)-actualScatteringLogDerivativeDensity Γ C E r+
          (conj ((Φ t).trace)*Complex.exp ((2*t-1)*(Real.log T:ℂ))-
            ((Φ t).trace)*Complex.exp ((1-2*t)*(Real.log T:ℂ)))/(2*t-1) := by
  classical
  letI : IsFiniteMeasure μ := ⟨hArea.lt_top⟩
  obtain ⟨T₀,hT₀,hN,hCut⟩ := exists_native_cutoff_zero_above_height_one_periods Γ C hE
  refine ⟨T₀,hT₀,hN,?_⟩
  intro T hT r hr t Φ
  have hTpos : 0<T := zero_lt_one.trans_le (hT₀.trans hT)
  have hNative (i : Fin C.count) : C.height i<T := (hN i).trans_le hT
  let Y := max (T+1) (1/(2*Real.sinh (1/4))+1)
  have hY₁ : T+1≤Y := le_max_left _ _
  have hY : 0<Y := (by linarith : 0<T+1).trans_le hY₁
  have hDeep : 1/(2*Real.sinh (1/4))<Y := (lt_add_one _).trans_le (le_max_right _ _)
  have htRe : t.re=1/2 := by simp [t,Complex.add_re,Complex.mul_re]
  have htConj : conj t=1-t := by
    dsimp [t]
    simp only [map_add,map_div₀,map_one,map_ofNat,map_mul,Complex.conj_ofReal,Complex.conj_I]
    ring
  have ht₀ : 2*t-1≠0 := by
    have him : (2*t-1).im=2*r := by
      simp [t,Complex.sub_im,Complex.add_im,Complex.mul_im]
    intro hz
    have hi := congrArg Complex.im hz
    rw [him,Complex.zero_im] at hi
    exact hr (by linarith)
  have hEigen : conj (t*(1-t))=t*(1-t) := by
    simp only [map_mul,map_sub,map_one,htConj]
    ring
  have hUnit := (actual_critical_scattering Γ C E hE hArea).1 r |>.2
  have hU : (Φ t)ᴴ*Φ t=1 := Matrix.mem_unitaryGroup_iff'.mp hUnit
  have hDet := (actual_scattering_determinant_critical Γ C E hE hArea r).2
  have hInv : (Φ t).det≠0 := by
    change scatteringDeterminant Γ C E t≠0
    intro hh
    rw [show scatteringDeterminant Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)=0 from hh,norm_zero] at hDet
    norm_num at hDet
  have hData (j : Fin C.count) :=
    exists_original_maass_selberg_regular_graph_germ Γ C hG hArea E hE j hNative
      hY₁ hY hDeep (hCut T hT) t htRe
  choose ρ G F U hρ hGA hF hA hProof using hData
  have hBall (j : Fin C.count) : t∈ball t (ρ j) := mem_ball_self (hρ j)
  have hCoeff (i j : Fin C.count) : (incomingCoefficient i j:ℂ)=(if i=j then 1 else 0) := by
    by_cases h : i=j <;> simp [incomingCoefficient,h]
  let a (i j : Fin C.count) : ℂ := incomingCoefficient i j
  let ξ (y : ℝ) := 1-Real.smoothTransition (y-T)
  let M (s : ℂ) (i j : Fin C.count) := maassSelbergHeightWaves s (a i j) (Φ s i j)
  let seam (j : Fin C.count) (s : ℂ) (i : Fin C.count) := ∫ y in T..T+1,
    ((ξ y)^2*(1/y^2):ℝ) • (conj (M t i j y)*M s i j y)
  let A (j : Fin C.count) (s : ℂ) := ⟪(G j t).1,(G j s).1⟫_ℂ-∑ i,seam j s i
  have hMean (j : Fin C.count) (s : ℂ) (hs : s∈ball t (ρ j))
      (i : Fin C.count) (y : ℝ) (hy : y∈Icc T (T+1)) :
      (∫ x in Icc (0:ℝ) 1,U j s (Cusps.horocyclePoint Γ (C.scaling i) x
        ⟨y,(C.height_pos i).trans ((hNative i).trans_le hy.1)⟩))=(ξ y:ℂ)*M s i j y := by
    have h := (hProof j s hs).2.2.2.2.2 i
      ⟨y,(C.height_pos i).trans ((hNative i).trans_le hy.1)⟩ ((hNative i).trans_le hy.1)
    rw [h]
    simp only [M,maass_selberg_height_as_powers s _ _ (hTpos.trans_le hy.1),ξ,Complex.ofReal_sub,
      Complex.ofReal_one,a,hCoeff,Φ]
    split_ifs <;> simp
  have hD (i j : Fin C.count) : DifferentiableAt ℂ (fun s => Φ s i j) t :=
    (hA j i t (hBall j)).differentiableAt
  have hC (j : Fin C.count) : ContinuousAt (A j) t := by
    have hI : ContinuousAt (fun s => ⟪(G j t).1,(G j s).1⟫_ℂ) t :=
      continuousAt_const.inner ((hGA j t (hBall j)).continuousAt.fst)
    have hS (i : Fin C.count) : ContinuousAt (fun s => seam j s i) t := by
      have h := maass_selberg_band_pair_continuousOn (a i j) (fun s => Φ s i j) t
        (fun s hs => (hA j i s hs).continuousAt.continuousWithinAt) hTpos
      exact (h t (hBall j)).continuousAt (isOpen_ball.mem_nhds (hBall j))
    exact hI.sub ((tendsto_finsetSum Finset.univ fun i _ => (hS i).tendsto))
  have hGraphs (j : Fin C.count) (s : ℂ) (hs : s∈ball t (ρ j)) :
      ((G j s).1,(s*(1-s)) • (G j s).1-(F j j s+∑ i,Φ s i j • F j i (1-s)))∈
        (laplacian Γ hG).graph := by
    have h := (hProof j s hs).1
    rwa [(show G j s=((G j s).1,(G j s).2) from rfl),(hProof j s hs).2.1,sub_sub] at h
  have hPairs (j : Fin C.count) : ∀ᶠ s in 𝓝[≠] t,
      (s*(1-s)-t*(1-t))*A j s=-(∑ i,maassSelbergColumnBoundary Φ s t T i j) := by
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds (hBall j))] with s hs
    have hS := hProof j s hs
    have hT' := hProof j t (hBall j)
    have hGlobal := original_maass_selberg_column_pair Γ C hG (F j) s t j (fun i => Φ s i j)
      (fun i => Φ t i j) hTpos hNative (fun i z => (hF j i z).2)
      (G j s).1 (G j t).1 (U j s) (U j t)
      hS.2.2.1 hT'.2.2.1 hS.2.2.2.1 hT'.2.2.2.1 (hGraphs j s hs) (hGraphs j t (hBall j))
    have h := hGlobal
      (by simpa only [M,a,hCoeff,ξ] using hMean j s hs)
      (by simpa only [M,a,hCoeff,ξ] using hMean j t (hBall j))
    simpa only [hEigen,A,seam,maassSelbergColumnBoundary,a,M,hCoeff,ξ] using h
  have hNorm (j : Fin C.count) := original_sharply_truncated_column_norm Γ C E j t hNative
    (G j t).1 (U j t) (hProof j t (hBall j)).2.2.1 (hProof j t (hBall j)).2.2.2.1
    (hProof j t (hBall j)).2.2.2.2.1
    (by simpa only [M,a,hCoeff,ξ,Φ] using hMean j t (hBall j))
  refine ⟨fun j => (hNorm j).1,?_⟩
  push_cast
  have hNrm (j : Fin C.count) :
      (↑(∫ p,‖originalSharpEisenstein Γ C E j t T p‖^2 ∂μ : ℝ):ℂ)=A j t := by simpa only [A,seam,M,a,hCoeff,ξ,Φ] using (hNorm j).2
  simp_rw [hNrm]
  exact maass_selberg_critical_trace_from_column_pairs Φ A t T hTpos htConj ht₀ hU hInv hD hC hPairs

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
