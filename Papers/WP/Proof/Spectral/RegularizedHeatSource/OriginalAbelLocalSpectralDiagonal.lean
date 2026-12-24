import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalAbelWeightedSpectralRows
import Papers.WP.Proof.Spectral.RegularizedHeatSource.OriginalSmoothLocalTests
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveCompactKernelQuadratic
import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveSeparateSpectralDiagonals
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CriticalEisensteinContinuousRepresentative
import Papers.WP.Proof.Spectral.Huang.AmbientSource.UniformAbelKernel

/-! The genuine positive original Abel kernel diagonal is the fixed point
and critical Eisenstein square density, from shrinking physical tests. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane InnerProductSpace ENNReal Topology ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Local WP.V5.Local.Representation WP.V5.AmbientSpectral
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualSmoothL2
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph l.group))
  (C : Cusps.CuspAtlas l.group)

local notation "D" => l.group
local notation "Q" => ActualPDE.Surface D
local notation "V" => ActualPDE.L2Space D
local notation "μ" => ActualPDE.surfaceArea D

local instance originalDiagonalModeSpace : MeasurableSpace (OriginalPointMode D hG) := ⊤
local instance originalDiagonalModeMeasurableSingleton : MeasurableSingletonClass (OriginalPointMode D hG) :=
  ⟨fun _ => trivial⟩

variable [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea l.group)]
include hFinite

/-- The genuine spatial representative of the fixed original point mode. -/
def originalPointModeFunction (z : OriginalPointMode D hG) : Q→ℂ :=
  (exists_original_point_mode_representative D hG z).choose

private theorem originalPointModeFunction_spec (z : OriginalPointMode D hG) :
    ∃ h : ActualPDE.IsSmoothSquareIntegrable D (originalPointModeFunction Γ l hG z),
      Continuous (originalPointModeFunction Γ l hG z) ∧
      h.2.toLp (originalPointModeFunction Γ l hG z)=originalPointModeVector D hG z :=
  (exists_original_point_mode_representative D hG z).choose_spec

private theorem real_kernel_diagonal_pairing (K : Q→Q→ℝ) (v : Q→ℝ) :
    (∫ x : Q, inner ℂ (v x:ℂ) (∫ y : Q,(K x y:ℂ)*(v y:ℂ) ∂μ) ∂μ).re =
      compactKernelPairing μ K v v := by
  unfold compactKernelPairing
  have h (x : Q) : inner ℂ (v x:ℂ) (∫ y : Q,(K x y:ℂ)*(v y:ℂ) ∂μ) =
      ((v x*(∫ y,K x y*v y ∂μ):ℝ):ℂ) := by
    rw [RCLike.inner_apply']
    change conj (v x:ℂ)*(∫ y : Q,(K x y:ℂ)*(v y:ℂ) ∂μ)=_
    simp_rw [Complex.conj_ofReal,←Complex.ofReal_mul,integral_complex_ofReal]
    exact (Complex.ofReal_mul _ _).symm
  simp_rw [h,integral_complex_ofReal,Complex.ofReal_re]

/-- The actual positive local pretrace diagonal, including the literal
spatial point modes and full normalized critical Eisenstein rows. -/
theorem original_positive_abel_local_pretrace
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification D C E)
    (f : ℝ→ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hfc : HasCompactSupport f)
    (hEven : Function.Even f) {T : ℝ} (hT : 0≤T) (hfT : ∀ x>T, f x=0)
    (q : ℝ→ℝ) (hq : Measurable q) (M : ℝ) (hM : ∀ x, 0≤q x ∧ q x≤M)
    (hqf : ∀ x≥0, q x=originalAbelEnergyMultiplier f x) (x : Q) :
    let ν := (volume : Measure ℝ).prod (Measure.count : Measure (Fin C.count))
    let p (z : OriginalPointMode D hG) :=
      (Real.sqrt (q z.1.val):ℂ)*conj (originalPointModeFunction Γ l hG z x)
    let c (w : ℝ×Fin C.count) :=
      (Real.sqrt (q (criticalSpectralEnergy w.1)/(4*Real.pi)):ℂ)*
        E w.2 ((1/2:ℂ)+(w.1:ℂ)*Complex.I) x
    MemLp p 2 Measure.count ∧ MemLp c 2 ν ∧
      (∫ z, ‖p z‖^2 ∂Measure.count)+(∫ w, ‖c w‖^2 ∂ν)=orbitAbelKernel D f x x := by
  intro ν p c
  let d (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hd (n : ℕ) : 0<d n := by dsimp [d]; positivity
  have hd₀ : Tendsto d atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
    change Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)⁻¹) atTop (𝓝 0) at h
    simpa only [d,Nat.cast_add,Nat.cast_one,one_div] using h
  have hChoice (n : ℕ) := exists_original_positive_local_test D x (hd n)
  choose ρ hρ hρC hSupp hPos hOne hs using hChoice
  let g (n : ℕ) (y : Q) := (ρ n y:ℂ)
  have hGComp (n : ℕ) : HasCompactSupport (g n) := (hρC n).comp_left Complex.ofReal_zero
  have hGCont (n : ℕ) : Continuous (g n) := Complex.continuous_ofReal.comp (hρ n)
  let K := orbitAbelKernel D f
  have hK : Continuous (Function.uncurry K) := continuous_orbitAbelKernel D f hf hEven T hT hfT
  let P (n m : ℕ) := compactKernelPairing μ K (ρ n) (ρ m)
  have hρI (n : ℕ) : Integrable (ρ n) μ := (hρ n).integrable_of_hasCompactSupport (hρC n)
  have hP := positive_local_double_test_tendsto_diagonal μ K hK x ρ hρ hρC hPos hOne d hd₀ hSupp
  let a (n : ℕ) := originalAbelPointRow Γ l hG q ((hs n).2.toLp (g n))
  let b (n : ℕ) := originalAbelContinuousRow Γ l C E q (g n)
  have hRow (n : ℕ) : ∃ (ha : MemLp (a n) 2 Measure.count) (hb : MemLp (b n) 2 ν),
      ‖ha.toLp (a n)‖^2+‖hb.toLp (b n)‖^2=P n n := by
    obtain ⟨ha,hb,hAB⟩ := original_abel_weighted_spectral_rows Γ l hG C E hE f hf hfc hEven
      hT hfT q hq M hM hqf (g n) (hs n) (hGComp n)
    exact ⟨ha,hb,hAB.trans (real_kernel_diagonal_pairing Γ l K (ρ n))⟩
  choose ha hb hSelf using hRow
  have hPosCoef (u : Q→ℂ) (hu : Continuous u) (huC : HasCompactSupport u)
      (r : ℝ) (i : Fin C.count) :
      Integrable (fun y => conj (u y)*E i ((1/2:ℂ)+(r:ℂ)*Complex.I) y) μ := by
    let S := (1/2:ℂ)+(r:ℂ)*Complex.I
    have hr : S.re=1/2 := by norm_num [S,Complex.add_re,Complex.mul_re]
    have hECont := original_critical_eisenstein_spatial_continuous D C hG (measure_ne_top _ _) E hE i hr
    apply ((Complex.continuous_conj.comp hu).mul hECont).integrable_of_hasCompactSupport
    apply huC.mono'
    intro y hy
    exact subset_tsupport _ (fun he => hy (by simp [he]))
  have hDiff (n m : ℕ) : dist ((ha n).toLp (a n)) ((ha m).toLp (a m))^2+
      dist ((hb n).toLp (b n)) ((hb m).toLp (b m))^2 =P n n-P n m-P m n+P m m := by
    let v := g n-g m
    have hvC : HasCompactSupport v := (hGComp n).sub (hGComp m)
    have hv : ActualPDE.IsSmoothSquareIntegrable D v := by
      refine ⟨?_,(hs n).2.sub (hs m).2⟩
      have hLift : ActualPDE.zeroExtendedLift D v =
          ActualPDE.zeroExtendedLift D (g n)-ActualPDE.zeroExtendedLift D (g m) := by
        funext y
        by_cases hy : 0<y.im <;> simp [ActualPDE.zeroExtendedLift,v,hy]
      rw [hLift]
      exact (hs n).1.sub (hs m).1
    obtain ⟨ha',hb',hRead⟩ := original_abel_weighted_spectral_rows Γ l hG C E hE f hf hfc hEven
      hT hfT q hq M hM hqf v hv hvC
    have haEq : originalAbelPointRow Γ l hG q (hv.2.toLp v)=a n-a m := by
      funext z
      have hTo : hv.2.toLp v=(hs n).2.toLp (g n)-(hs m).2.toLp (g m) :=
        MemLp.toLp_sub (hs n).2 (hs m).2
      simp only [originalAbelPointRow,a,Pi.sub_apply,hTo,inner_sub_right,mul_sub]
    have hbEq : originalAbelContinuousRow Γ l C E q v=b n-b m := by
      funext w
      change _ = b n w-b m w
      simp only [originalAbelContinuousRow,v,Pi.sub_apply,map_sub,sub_mul]
      rw [integral_sub (hPosCoef (g n) (hGCont n) (hGComp n) w.1 w.2)
        (hPosCoef (g m) (hGCont m) (hGComp m) w.1 w.2),mul_sub]
      rfl
    have haL : ha'.toLp _=(ha n).toLp (a n)-(ha m).toLp (a m) := by
      rw [←MemLp.toLp_sub]
      exact MemLp.toLp_congr ha' ((ha n).sub (ha m)) (ae_of_all _ (congrFun haEq))
    have hbL : hb'.toLp _=(hb n).toLp (b n)-(hb m).toLp (b m) := by
      rw [←MemLp.toLp_sub]
      exact MemLp.toLp_congr hb' ((hb n).sub (hb m)) (ae_of_all _ (congrFun hbEq))
    rw [dist_eq_norm,dist_eq_norm,←haL,←hbL,hRead]
    have hvReal : v=fun y => ((ρ n-ρ m) y:ℂ) := by
      funext y
      exact (Complex.ofReal_sub _ _).symm
    rw [hvReal,real_kernel_diagonal_pairing Γ l K (ρ n-ρ m)]
    exact compact_kernel_pairing_sub_self μ K hK (ρ n) (ρ m) (hρ n) (hρ m) (hρC n) (hρC m)
  have hP0 (z : OriginalPointMode D hG) : Tendsto (fun n => a n z) atTop (𝓝 (p z)) := by
    let φ := originalPointModeFunction Γ l hG z
    obtain ⟨hφ,hφC,hφV⟩ := originalPointModeFunction_spec Γ l hG z
    have hφI (n : ℕ) : Integrable (fun y => ρ n y • conj (φ y)) μ := by
      apply ((hρ n).smul (Complex.continuous_conj.comp hφC)).integrable_of_hasCompactSupport
      apply (hρC n).mono'
      intro y hy
      exact subset_tsupport _ (fun he => hy (by simp [he]))
    have hPoint := positive_local_test_tendsto_value μ x ρ hρI hPos hOne d hd₀ hSupp
      (fun y => conj (φ y)) (Complex.continuous_conj.continuousAt.comp hφC.continuousAt) hφI
    refine (hPoint.const_mul (Real.sqrt (q z.1.val):ℂ)).congr' (Eventually.of_forall ?_)
    intro n
    change _=originalAbelPointRow Γ l hG q ((hs n).2.toLp (g n)) z
    rw [originalAbelPointRow,←hφV,MeasureTheory.L2.inner_def]
    congr 1
    apply integral_congr_ae
    filter_upwards [hφ.2.coeFn_toLp,(hs n).2.coeFn_toLp] with y hφy hy
    simp [hφy,hy,RCLike.inner_apply,g,φ,Complex.real_smul]
  have hC0 (w : ℝ×Fin C.count) : Tendsto (fun n => b n w) atTop (𝓝 (c w)) := by
    let S := (1/2:ℂ)+(w.1:ℂ)*Complex.I
    have hs₀ : S.re=1/2 := by norm_num [S,Complex.add_re,Complex.mul_re]
    have hECont := original_critical_eisenstein_spatial_continuous D C hG (measure_ne_top _ _) E hE w.2 hs₀
    have hEI (n : ℕ) : Integrable (fun y => ρ n y • E w.2 S y) μ := by
      apply ((hρ n).smul hECont).integrable_of_hasCompactSupport
      apply (hρC n).mono'
      intro y hy
      exact subset_tsupport _ (fun he => hy (by simp [he]))
    have hGrad := positive_local_test_tendsto_value μ x ρ hρI hPos hOne d hd₀ hSupp
      (E w.2 S) hECont.continuousAt hEI
    simpa only [c,b,originalAbelContinuousRow,g,Complex.real_smul,Complex.conj_ofReal] using
      hGrad.const_mul (Real.sqrt (q (criticalSpectralEnergy w.1)/(4*Real.pi)):ℂ)
  exact positive_kernel_diagonal_of_two_spectral_row_limits Measure.count ν a ha p b hb c
    (ae_of_all _ hP0) (ae_of_all _ hC0) P (K x x) hP hSelf hDiff

end WP.V5.Stage1.RegularizedHeat
