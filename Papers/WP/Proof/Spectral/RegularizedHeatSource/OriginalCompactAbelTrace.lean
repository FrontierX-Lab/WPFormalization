import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalSharpPhaseWindow
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalSharpCuspTailTransfer
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelGeometricFinitePart
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelRetainedExhaustion
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelTruncatedSpectralTrace
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositivePhaseIntegratedLimit
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveFrequencyWindowRates
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelPrimitiveOrbitals

/-! The exact actual compact positive Abel trace, obtained by matching
its retained geometric and spectral finite parts on the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Spectral.DetectorProof
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local notation "D" => C.lift.group
local notation "Q" => ActualPDE.Surface D
local notation "μ" => ActualPDE.surfaceArea D

/-- The finite-part identity for every positive original compact Abel test
with the fixed same phase and pole densities. -/
def OriginalCompactPositiveAbelTrace
    (hG : GraphSingleValued (closedDifferentialGraph D))
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (S P : ℝ→ℝ) : Prop :=
    let b (r : ℝ) := (scatteringMatrix D C.atlas E ((1/2:ℂ)+(r:ℂ)*Complex.I)).trace
    ∀ (f H q : ℝ→ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → Function.Even f →
        ∀ T>0, (∀ u>T,f u=0) → Continuous H → Integrable H → (∀ r,0≤H r) →
        Integrable (fun r => ‖H r‖*r^2) →
        (∀ u : ℝ,(∫ r : ℝ,H r*Real.cos (r*u))=2*Real.pi*f u) →
        H 0=2*(∫ u in Ioi (0:ℝ),f u) → Measurable q →
        (∃ B,∀ x,0≤q x ∧ q x≤B) →
        (∀ x≥0,q x=originalAbelEnergyMultiplier f x) →
        (∀ r,q (criticalSpectralEnergy r)=H r) →
        Integrable q (pointSpectralMeasure (laplacian D hG)) →
        Integrable (fun r => H r*S r) ∧
        (∫ x,q x ∂pointSpectralMeasure (laplacian D hG))+
          (1/(4*Real.pi))*(∫ r,H r*(S r+P r))+
          (n:ℝ)/(2*Real.pi)*(∫ r : ℝ,H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2))-
          ((n:ℝ)-(b 0).re)*H 0/4 =
          Measure.real μ univ*radialKernel f 0+originalAbelPrimitiveTrace D f

/-- One original nonnegative phase works for every compact positive Abel
test. Its absolute integral is established before the finite-part identity. -/
theorem exists_original_compact_positive_abel_trace
    (hG : GraphSingleValued (closedDifferentialGraph D)) (hArea : μ univ≠⊤)
    (E : Fin C.atlas.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C.atlas E) :
    ∃ S P : ℝ→ℝ, Continuous S ∧ (∀ r,0≤S r) ∧ Continuous P ∧
      (∃ B≥0,∀ r,|P r|≤B) ∧
      (∀ r,-(actualScatteringLogDerivativeDensity D C.atlas E r).re=S r+P r) ∧
      OriginalCompactPositiveAbelTrace C hG E S P := by
  classical
  let b (r : ℝ) := (scatteringMatrix D C.atlas E ((1/2:ℂ)+(r:ℂ)*Complex.I)).trace
  letI : IsFiniteMeasure μ := ⟨hArea.lt_top⟩
  obtain ⟨N,poles,base,S,hPoles,hBase,hS,hS₀,hSplit,hb,hDiff,hIm,hbB,hP,T₀,B,M,
      hT₀,hB,hM,hPB,hSlope,hNative,hSharp⟩ := exists_original_sharp_phase_bound D C.atlas hG hArea E hE
  let P (r : ℝ) := 2*Real.log base-∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2)
  have hSplit' (r : ℝ) : -(actualScatteringLogDerivativeDensity D C.atlas E r).re=S r+P r := by
    rw [hSplit r]
    dsimp [P]
    ring
  refine ⟨S,P,hS,hS₀,hP,⟨B,hB,hPB⟩,hSplit',?_⟩
  obtain ⟨U₀,hU₀,_,hTransfer⟩ := exists_original_sharp_cusp_tail_transfer C hG hArea E hE
  obtain ⟨V₀,hV₀,_,hSharpLp⟩ := exists_original_maass_selberg_sharp_trace D C.atlas hG hArea E hE
  let C₀ := max T₀ (max U₀ V₀)
  let X (m : ℕ) : ℝ := C₀+((m:ℝ)+1)
  let Z (m : ℕ) : ℝ := X m+2
  let Y (m : ℕ) : ℝ := (Z m)^2
  let c (m : ℕ) : ℝ := 2*(C.atlas.count:ℝ)*Real.log (Y m)
  let η (m : ℕ) : ℝ := ((Z m)/Y m)^2
  let k (m : ℕ) : ℝ := B*(1+Real.log (X m))
  let s (r : ℝ) : ℂ := (1/2:ℂ)+(r:ℂ)*Complex.I
  let K (m : ℕ) := retainedSourceCuspLocus C (Y m)
  let A (m : ℕ) (r : ℝ) : ℝ := ∑ j,∫ p in K m,‖E j (s r) p‖^2 ∂μ
  let A' (m : ℕ) (r : ℝ) : ℝ :=
    ∑ j,∫ p in (K m)ᶜ,‖originalSharpEisenstein D C.atlas E j (s r) (Y m) p‖^2 ∂μ
  let O (m : ℕ) (r : ℝ) := criticalFourierSeam b (2*Real.log (Y m)) r
  have hNat : C.atlas.count=n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hX (m : ℕ) : C₀≤X m := le_add_of_nonneg_right (by positivity)
  have hX₀ (m : ℕ) : 1≤X m := hT₀.trans ((le_max_left _ _).trans (hX m))
  have hZ (m : ℕ) : 3≤Z m := by dsimp [Z]; linarith only [hX₀ m]
  have hZY (m : ℕ) : Z m≤Y m := by dsimp [Y]; nlinarith only [hZ m]
  have hXY (m : ℕ) : X m≤Y m := (le_add_of_nonneg_right (by norm_num : 0≤(2:ℝ))).trans (hZY m)
  have hT (m : ℕ) : T₀≤X m := (le_max_left _ _).trans (hX m)
  have hU (m : ℕ) : U₀≤X m := ((le_max_left U₀ V₀).trans (le_max_right T₀ _)).trans (hX m)
  have hV (m : ℕ) : V₀≤Y m := (((le_max_right U₀ V₀).trans (le_max_right T₀ _)).trans (hX m)).trans (hXY m)
  have hXLim : Tendsto X atTop atTop := by
    exact tendsto_atTop_add_const_left atTop C₀ (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hZLim : Tendsto Z atTop atTop := tendsto_atTop_add_const_right atTop 2 hXLim
  have hYLim : Tendsto Y atTop atTop := (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hZLim
  have hL : Tendsto (fun m => 2*Real.log (Y m)) atTop atTop :=
    (Real.tendsto_log_atTop.comp hYLim).const_mul_atTop (by norm_num)
  have hLogY (m : ℕ) : 0≤Real.log (Y m) := Real.log_nonneg ((hX₀ m).trans (hXY m))
  have hC₀ (m : ℕ) : 0≤c m := mul_nonneg (by positivity) (hLogY m)
  have hηinv (m : ℕ) : η m=(Y m)⁻¹ := by
    have h : Z m≠0 := (by linarith only [hZ m] : 0<Z m).ne'
    dsimp only [η,Y]
    field_simp [h]
  have hηB (m : ℕ) : 0≤η m ∧ η m≤1/2 := by
    have hYi : 2≤Y m := (by linarith only [hZ m] : 2≤Z m).trans (hZY m)
    rw [hηinv m,inv_eq_one_div]
    exact ⟨by positivity,div_le_div_of_nonneg_left zero_le_one (by norm_num) hYi⟩
  have hηL : Tendsto η atTop (𝓝 0) := (tendsto_inv_atTop_zero.comp hYLim).congr (fun m => (hηinv m).symm)
  have hk₀ (m : ℕ) : 0≤k m := by dsimp [k]; exact mul_nonneg hB (by linarith [Real.log_nonneg (hX₀ m)])
  have hηk : Tendsto (fun m => η m*k m) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero.comp hZLim).const_mul B
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa only [mul_zero,Function.comp_apply] using ht)
    · exact Eventually.of_forall fun m => mul_nonneg (hηB m).1 (hk₀ m)
    · exact Eventually.of_forall fun m => by
        rw [hηinv m]
        have hZm : 0<Z m := by linarith only [hZ m]
        have hXpos : 0<X m := zero_lt_one.trans_le (hX₀ m)
        have hLog := Real.log_le_sub_one_of_pos hXpos
        have hk : k m≤B*Z m := by
          apply mul_le_mul_of_nonneg_left _ hB
          dsimp only [Z]
          linarith only [hLog]
        refine (mul_le_mul_of_nonneg_left hk (by positivity : 0≤(Y m)⁻¹)).trans_eq ?_
        dsimp only [Y]
        field_simp [hZm.ne']
  have hCbound (m : ℕ) : c m≤(4*(C.atlas.count:ℝ)*(C₀+3))*((m:ℝ)+1) := by
    have hZpos : 0<Z m := by linarith only [hZ m]
    have hZZ : Real.log (Y m)=2*Real.log (Z m) := by simp [Y,Real.log_pow]
    have hLog := Real.log_le_sub_one_of_pos hZpos
    have hm : 1≤(m:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hCpos : 0≤C₀+2 := by
      have := hT₀.trans (le_max_left T₀ (max U₀ V₀))
      dsimp [C₀]
      linarith
    have hZB : Z m≤(C₀+3)*((m:ℝ)+1) := by
      dsimp [Z,X]
      nlinarith only [mul_nonneg hCpos (sub_nonneg.mpr hm)]
    dsimp only [c]
    rw [hZZ]
    have h := mul_le_mul_of_nonneg_left (hLog.trans ((sub_le_self _ zero_le_one).trans hZB))
      (show 0≤4*(C.atlas.count:ℝ) by positivity)
    linarith only [h]
  have hExact (m : ℕ) (r : ℝ) (hr : r≠0) : A m r+A' m r=c m+S r+P r+O m r := by
    have hh := (hSharp (Y m) ((hT m).trans (hXY m)) r hr).1
    have hp (j : Fin C.atlas.count) := original_retained_sharp_norm_partition C E j (s r) (Y m)
      ((hSharpLp (Y m) (hV m) r hr).1 j)
    simpa only [hp,Finset.sum_add_distrib,A,A',K,c,s,P,O,b] using hh
  have hSmall (m : ℕ) (r : ℝ) (hr : r≠0) (hw : r∈frequencyWindow m) : A' m r≤η m*(S r+k m) := by
    have hR : |r|≤Z m := (abs_le.mpr hw).trans (by
      have := hT₀.trans (le_max_left T₀ (max U₀ V₀))
      dsimp [Z,X,C₀]
      linarith)
    have hh : A' m r≤η m*(∑ j,∫ p,‖originalSharpEisenstein D C.atlas E j (s r) (X m) p‖^2 ∂μ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => hTransfer (X m) (hU m) (Y m) (hZY m) r hR hr j
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (hηB m).1)
    have hb := (abs_le.mp ((hSharp (X m) (hT m) r hr).2)).2
    linarith only [hb]
  dsimp only [OriginalCompactPositiveAbelTrace]
  intro f H q hf hfc hEven T hTpos hSupp hH hHI hH₀ hH₂ hInv hHalf hq hqB hqf hqH hqI
  obtain ⟨Q₀,hQ₀⟩ := hqB
  let Point := ∫ x,q x ∂pointSpectralMeasure (laplacian D hG)
  let Geo := Measure.real μ univ*radialKernel f 0+
    (n:ℝ)*(H 0/4-(1/(2*Real.pi))*∫ r : ℝ,H r*((Complex.digamma (1+Complex.I*(r:ℂ))).re+Real.log 2))+
    originalAbelPrimitiveTrace D f
  let g (y : ℝ) := ∫ p in retainedSourceCuspLocus C y,orbitAbelKernel D f p p ∂μ
  let pt (y : ℝ) := ∑' j : OriginalPointMode D hG, q j.1.val*
    ∫ p in retainedSourceCuspLocus C y,‖originalPointModeFunction Γ C.lift hG j p‖^2 ∂μ
  have hGeo : Tendsto (fun y => g y-(n:ℝ)*f 0*Real.log y) atTop (𝓝 Geo) :=
    original_compact_abel_geometric_finite_part C hArea f H hf hfc hEven T hTpos hSupp hHI hH₂ hInv hHalf
  have hPt : Tendsto pt atTop (𝓝 Point) :=
    original_retained_point_sum_limit C hG E hE q (fun x => (hQ₀ x).1) hqI
  have hTr (m : ℕ) : Integrable (fun r => H r*A m r) ∧
      g (Y m)=pt (Y m)+(1/(4*Real.pi))*∫ r,H r*A m r := by
    have hK := original_labelled_retained_compact C (Y m) (fun i =>
      (hNative i).le.trans ((hT m).trans (hXY m)))
    have h := original_positive_abel_truncated_spectral_trace Γ C.lift hG C.atlas E hE
      f hf hfc hEven hTpos.le hSupp q hq Q₀ hQ₀ hqf (K m) hK
    simpa only [hqH,s,A,pt,g,K] using h
  have hInv₀ : (∫ r,H r)=2*Real.pi*f 0 := by simpa using hInv 0
  have hCut : Tendsto (fun m => (∫ r,H r*A m r)-c m*(∫ r,H r)) atTop
      (𝓝 (4*Real.pi*(Geo-Point))) := by
    have h := (((hGeo.comp hYLim).sub (hPt.comp hYLim)).const_mul (4*Real.pi))
    refine h.congr fun m => ?_
    change 4*Real.pi*(g (Y m)-(n:ℝ)*f 0*Real.log (Y m)-pt (Y m))=
      (∫ r,H r*A m r)-c m*(∫ r,H r)
    rw [(hTr m).2,hInv₀]
    dsimp only [c]
    rw [hNat]
    field_simp [Real.pi_ne_zero] <;> ring
  have hHI₂ : Integrable (fun r => H r*r^2) := hH₂.congr (ae_of_all _ fun r => by
    change ‖H r‖*r^2=H r*r^2
    rw [Real.norm_of_nonneg (hH₀ r)])
  have hcLim := frequencyWindow_linear_tail_tendsto_zero H hH₀ hHI hHI₂ c
    (4*(C.atlas.count:ℝ)*(C₀+3)) (by
      have := hT₀.trans (le_max_left T₀ (max U₀ V₀))
      dsimp [C₀] at *
      positivity) (fun m => ⟨hC₀ m,hCbound m⟩)
  have hPO : Integrable (fun r => H r*P r) := by
    apply (hHI.norm.const_mul B).mono' (hH.mul hP).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      change ‖H r*P r‖≤B*‖H r‖
      rw [norm_mul,Real.norm_eq_abs (P r),mul_comm B]
      exact mul_le_mul_of_nonneg_left (hPB r) (norm_nonneg _)
  have hoe (m : ℕ) : Measurable (O m) := by
    unfold O criticalFourierSeam
    exact Complex.continuous_re.measurable.comp
      ((Complex.continuous_conj.measurable.comp hb.measurable |>.mul (by fun_prop)).sub
        (hb.measurable.mul (by fun_prop)) |>.div (by fun_prop))
  have hoI (m : ℕ) : Integrable (fun r => H r*O m r) := by
    let B' := M+(C.atlas.count:ℝ)*|2*Real.log (Y m)|
    apply (hHI.norm.const_mul B').mono' (hH.measurable.mul (hoe m)).aestronglyMeasurable
    exact ae_of_all _ fun r => by
      change ‖H r*O m r‖≤B'*‖H r‖
      rw [norm_mul,Real.norm_eq_abs (O m r),mul_comm B']
      exact mul_le_mul_of_nonneg_left
        (critical_fourier_seam_abs_le b M (C.atlas.count:ℝ) hM (hbB 0) hSlope hIm (2*Real.log (Y m)) r)
        (norm_nonneg _)
  have hoTail := frequencyWindow_inverse_frequency_tail H hH₀ hHI O hoI
    (C.atlas.count:ℝ) (Nat.cast_nonneg _)
    (fun m r hr => (critical_fourier_seam_abs_le_norm_div b (2*Real.log (Y m)) r hr).trans
      (div_le_div_of_nonneg_right (hbB r) (abs_nonneg r)))
  have hoLim := (critical_fourier_seam_limit f H hHI (hf.continuous.integrable_of_hasCompactSupport hfc)
    hInv hHalf T hSupp b hb (deriv b 0) hDiff.hasDerivAt (C.atlas.count:ℝ) (Nat.cast_nonneg _) hbB hIm).comp hL
  obtain ⟨hInt,hResult⟩ := positive_phase_integrated_limit H S P hH hS hH₀ hS₀ hHI hP.measurable hPO
    A A' O c η k (fun m => (hTr m).1)
    (fun m r => Finset.sum_nonneg fun j _ => integral_nonneg fun p => sq_nonneg _)
    (fun m r => Finset.sum_nonneg fun j _ => integral_nonneg fun p => sq_nonneg _)
    hoI hExact hSmall hηB hk₀ hC₀ hηL hηk hcLim hoTail (4*Real.pi*(Geo-Point)) _ hCut hoLim
  refine ⟨hInt,?_⟩
  have hIntEq : (∫ r,H r*(S r+P r))=(∫ r,H r*S r)+(∫ r,H r*P r) := by
    simp_rw [mul_add]
    exact integral_add hInt hPO
  rw [hIntEq]
  dsimp only [Geo,Point,b] at hResult
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at hResult ⊢
  field_simp [Real.pi_ne_zero] at hResult ⊢
  nlinarith only [hResult]

end WP.V5.Stage1.RegularizedHeat
