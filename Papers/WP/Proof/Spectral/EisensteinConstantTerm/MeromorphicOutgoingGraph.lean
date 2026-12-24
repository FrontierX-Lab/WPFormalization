import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingResidualColumns
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.NonrealFormResponse
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicResidualMatrix
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicResidualIdentity

/-! The meromorphic physical cusp waves are reconstructed through the
original full form and its finite outgoing residual equations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

open Filter Set MeasureTheory Matrix
open scoped MatrixGroups UpperHalfPlane ENNReal Topology InnerProductSpace BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero ActualOperator PartialSpectral WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "D" => closedCoreFormGraph (univ : Set Q)
local notation "J" => originalCompleteFormMass Γ
local notation "V" => ActualOperator.H Γ

private theorem actual_cusp_parameter_im_ne_zero (s : ℂ) (hRe : 1/2<s.re) (hIm : s.im≠0) :
    (s*(1-s)).im≠0 := by
  have h : (s*(1-s)).im = (1-2*s.re)*s.im := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  rw [h]
  exact mul_ne_zero (by linarith) hIm

/-- Given the right physical outgoing remainder for a prescribed analytic
forcing, the original finite residual matrix continues it meromorphically. -/
theorem exists_meromorphic_original_outgoing_graph_remainder
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (F : Fin C.count → ℂ → V) (hFA : ∀ i s, AnalyticAt ℂ (F i) s)
    (hF : ∀ i s, (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T)
    (F₀ : ℂ → V) (hF₀ : ∀ s, AnalyticAt ℂ F₀ s)
    (k : ℂ → (Fin C.count → ℂ) → Q → ℂ)
    (hRightData : ∀ s : ℂ, 1/2<s.re → s.im≠0 →
      ∃ (B : Fin C.count → ℂ) (x : originalZeroMeanAtlasForm Γ C hArea Y hDeep),
        (∀ y : D, originalCompleteFormResidual Γ (s*(1-s)) y
          ((x : D),F₀ s+∑ i,B i • F i (1-s))=0) ∧
        ((J (x : D) : V) : Q→ℂ) =ᵐ[μ] k s B) :
    ∃ (β : ℂ → Fin C.count → ℂ) (W : ℂ → originalZeroMeanAtlasForm Γ C hArea Y hDeep),
      (∀ i, Meromorphic (fun s => β s i)) ∧ Meromorphic W ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀,
        (J (W s : D),(s*(1-s)) • J (W s : D)-(F₀ s+∑ i,β s i • F i (1-s))) ∈
          (laplacian Γ hG).graph) ∧
      (∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
        ((J (W s : D) : V) : Q→ℂ) =ᵐ[μ] k s (β s)) := by
  classical
  let Z := originalZeroMeanAtlasForm Γ C hArea Y hDeep
  let JZ := originalZeroMeanAtlasFormMass Γ C hArea Y hDeep
  have hJZ : IsCompactOperator JZ := original_zero_mean_atlas_form_mass_compact Γ C hG hArea Y hDeep
  let Λ (s : ℂ) := s*(1-s)
  have hΛ (s : ℂ) : AnalyticAt ℂ Λ s := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
  let Fout (i : Fin C.count) (s : ℂ) := F i (1-s)
  have hFout (i : Fin C.count) (s : ℂ) : AnalyticAt ℂ (Fout i) s :=
    (hFA i (1-s)).comp (analyticAt_const.sub analyticAt_id)
  obtain ⟨Xin,hXin,hXinEq⟩ := exists_meromorphic_compact_form_solution JZ hJZ Λ hΛ
    (fun s => -F₀ s) (fun s => (hF₀ s).neg)
  have hXout (i : Fin C.count) := exists_meromorphic_compact_form_solution JZ hJZ Λ hΛ
    (fun s => -Fout i s) (fun s => (hFout i s).neg)
  choose Xout hMout hXoutEq using hXout
  let X (s : ℂ) (β : Fin C.count → ℂ) : Z := Xin s+∑ i,β i • Xout i s
  let G (s : ℂ) (β : Fin C.count → ℂ) : V := F₀ s+∑ i,β i • Fout i s
  let Rin (s : ℂ) (y : D) := originalCompleteFormResidual Γ (Λ s) y ((Xin s : D),F₀ s)
  let Rout (s : ℂ) (y : D) (i : Fin C.count) := originalCompleteFormResidual Γ (Λ s) y
    ((Xout i s : D),Fout i s)
  have hRsum (s : ℂ) (y : D) (β : Fin C.count → ℂ) :
      originalCompleteFormResidual Γ (Λ s) y ((X s β : D),G s β) = Rin s y + Rout s y ⬝ᵥ β := by
    have hPair : ((X s β : D),G s β) = ((Xin s : D),F₀ s)+
        ∑ i,β i • ((Xout i s : D),Fout i s) := by
      apply Prod.ext <;> simp [X,G,Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,Submodule.coe_sum]
    rw [hPair,map_add,map_sum]
    simp only [map_smul,smul_eq_mul,Rin,Rout,dotProduct,mul_comm]
  have hNonrealSolves (s : ℂ) (hs : (Λ s).im≠0) (β : Fin C.count → ℂ) :
      ∀ v : Z, ⟪v,X s β⟫_ℂ-(Λ s+1)*⟪JZ v,JZ (X s β)⟫_ℂ = ⟪JZ v,-G s β⟫_ℂ := by
    intro v
    have hIn : Rin s (v : D)=0 := by
      simp only [Rin,original_complete_form_residual_apply]
      have h := hXinEq s hs v
      change ⟪(v : D),(Xin s : D)⟫_ℂ-(Λ s+1)*⟪J (v : D),J (Xin s : D)⟫_ℂ =
        ⟪J (v : D),-F₀ s⟫_ℂ at h
      rw [inner_neg_right] at h
      rw [h,neg_add_cancel]
    have hOut (i : Fin C.count) : Rout s (v : D) i=0 := by
      simp only [Rout,original_complete_form_residual_apply]
      have h := hXoutEq i s hs v
      change ⟪(v : D),(Xout i s : D)⟫_ℂ-(Λ s+1)*⟪J (v : D),J (Xout i s : D)⟫_ℂ =
        ⟪J (v : D),-Fout i s⟫_ℂ at h
      rw [inner_neg_right] at h
      rw [h,neg_add_cancel]
    have hEq := hRsum s (v : D) β
    rw [hIn,show Rout s (v : D)=0 from funext hOut,zero_dotProduct,add_zero,
      original_complete_form_residual_apply] at hEq
    change ⟪(v : D),(X s β : D)⟫_ℂ-(Λ s+1)*⟪J (v : D),J (X s β : D)⟫_ℂ =
      ⟪J (v : D),-G s β⟫_ℂ
    rw [inner_neg_right]
    exact eq_neg_of_add_eq_zero_left hEq
  have hRight (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0) : ∃ β : Fin C.count → ℂ,
      (∀ y : D, Rin s y+Rout s y ⬝ᵥ β=0) ∧
      ((J (X s β : D) : V) : Q→ℂ) =ᵐ[μ] k s β := by
    obtain ⟨β,x,hTest,hMass⟩ := hRightData s hs hIm
    have hN : (Λ s).im≠0 := actual_cusp_parameter_im_ne_zero s hs hIm
    have hxEq : x = X s β := by
      have hx (v : Z) : ⟪v,x⟫_ℂ-(Λ s+1)*⟪JZ v,JZ x⟫_ℂ = ⟪JZ v,-G s β⟫_ℂ := by
        have ht := hTest (v : D)
        rw [original_complete_form_residual_apply] at ht
        change ⟪(v : D),(x : D)⟫_ℂ-(Λ s+1)*⟪J (v : D),J (x : D)⟫_ℂ +
          ⟪J (v : D),G s β⟫_ℂ=0 at ht
        change ⟪(v : D),(x : D)⟫_ℂ-(Λ s+1)*⟪J (v : D),J (x : D)⟫_ℂ =
          ⟪J (v : D),-G s β⟫_ℂ
        rw [inner_neg_right]
        exact eq_neg_of_add_eq_zero_left ht
      rw [compact_form_response_eq_inverse JZ hJZ (Λ s) hN (-G s β) x hx,
        compact_form_response_eq_inverse JZ hJZ (Λ s) hN (-G s β) (X s β) (hNonrealSolves s hN β)]
    refine ⟨β,fun y => ?_,hxEq ▸ hMass⟩
    rw [←hRsum,←hxEq]
    exact hTest y
  let a : ℂ := 1+Complex.I
  have haR : 1/2<a.re := by norm_num [a,Complex.add_re]
  have haI : a.im≠0 := by norm_num [a,Complex.add_im]
  have haN : (Λ a).im≠0 := actual_cusp_parameter_im_ne_zero a haR haI
  have haOut : (1-a).re<1/2 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hSep (β : Fin C.count → ℂ) (hβ : ∀ y : D, Rout a y ⬝ᵥ β=0) : β=0 :=
    original_outgoing_residual_columns_separated Γ C hG hArea a haOut haN hT hYT hY hDeep
      (fun i => Fout i a) (fun i => hF i (1-a)) (fun i => Xout i a) β hβ
  obtain ⟨tests,hTests⟩ := exists_nonsingular_residual_test_matrix (Rout a) hSep
  let M (s : ℂ) : Matrix (Fin C.count) (Fin C.count) ℂ := fun index i => Rout s (tests index) i
  let b (s : ℂ) (index : Fin C.count) := -Rin s (tests index)
  have hInD (s : ℂ) : MeromorphicAt (fun s => (Xin s : D)) s := meromorphicAt_linear_test Z.subtypeL (hXin s)
  have hOutD (i : Fin C.count) (s : ℂ) : MeromorphicAt (fun s => (Xout i s : D)) s :=
    meromorphicAt_linear_test Z.subtypeL (hMout i s)
  have hMM (k i : Fin C.count) : Meromorphic (fun s => M s k i) :=
    original_complete_form_residual_meromorphic Γ Λ (fun s => (hΛ s).meromorphicAt)
      (fun s => (Xout i s : D)) (hOutD i) (Fout i) (fun s => (hFout i s).meromorphicAt) (tests k)
  have hbM (k : Fin C.count) : Meromorphic (fun s => b s k) := fun z =>
    (original_complete_form_residual_meromorphic Γ Λ (fun s => (hΛ s).meromorphicAt)
      (fun s => (Xin s : D)) hInD (F₀) (fun s => (hF₀ s).meromorphicAt) (tests k) z).neg
  have hA (k i : Fin C.count) : AnalyticAt ℂ (fun s => M s k i) a := by
    have h := compact_form_response_analyticAt_of_nonreal JZ hJZ Λ (fun s => -Fout i s)
      (Xout i) (hXoutEq i) a (hΛ a) (hFout i a).neg haN
    exact original_complete_form_residual_analyticAt Γ Λ (fun s => (Xout i s : D)) (Fout i)
      (tests k) a (hΛ a) ((Z.subtypeL.analyticAt (Xout i a)).comp h) (hFout i a)
  have hDet : ContinuousAt (fun s => (M s).det) a := (residual_det_analyticAt M a hA).continuousAt
  obtain ⟨β,hβ,hSolve⟩ := exists_meromorphic_residual_matrix_solver M b hMM hbM
  let W (s : ℂ) := X s (β s)
  let Fs (s : ℂ) := G s (β s)
  have hW : Meromorphic W := fun z => (hXin z).fun_add
    (MeromorphicAt.fun_sum fun i _ => (hβ i z).fun_smul (hMout i z))
  have hFs : Meromorphic Fs := fun z => (hF₀ z).meromorphicAt.fun_add
    (MeromorphicAt.fun_sum fun i _ => (hβ i z).fun_smul (hFout i z).meromorphicAt)
  have hRightEvery (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0) (hD : (M s).det≠0) :
      (∀ y : D, originalCompleteFormResidual Γ (Λ s) y ((W s : D),Fs s)=0) ∧
      ((J (W s : D) : V) : Q→ℂ) =ᵐ[μ] k s (β s) := by
    obtain ⟨B,hB,hOriginal⟩ := hRight s hs hIm
    have hBM : M s *ᵥ B = b s := by
      funext k
      change Rout s (tests k) ⬝ᵥ B = -Rin s (tests k)
      apply eq_neg_of_add_eq_zero_left
      simpa only [add_comm] using hB (tests k)
    have hSame : β s=B := Matrix.mulVec_injective_of_det_ne_zero hD ((hSolve s hD).trans hBM.symm)
    refine ⟨fun y => ?_,?_⟩
    · change originalCompleteFormResidual Γ (Λ s) y ((X s (β s) : D),G s (β s))=0
      rw [hRsum,hSame]
      exact hB y
    · simpa only [W,hSame] using hOriginal
  have hRightEq : ∀ᶠ s in 𝓝 a, ∀ y : D,
      originalCompleteFormResidual Γ (Λ s) y ((W s : D),Fs s)=0 := by
    have hRightNear : ∀ᶠ s : ℂ in 𝓝 a, 1/2<s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds haR
    have hImNear : ∀ᶠ s : ℂ in 𝓝 a, s.im≠0 :=
      (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds haI
    have hDetNear : ∀ᶠ s in 𝓝 a, (M s).det≠0 :=
      hDet.eventually (isClosed_singleton.isOpen_compl.mem_nhds hTests)
    filter_upwards [hRightNear,hImNear,hDetNear] with s hs hIm hD
    exact (hRightEvery s hs hIm hD).1
  have hDetPunctured (s₀ : ℂ) : ∀ᶠ s in 𝓝[≠] s₀, (M s).det≠0 := by
    apply meromorphic_residual_det_eventually_ne_zero _ _ a hDet hTests
    intro s
    exact residual_det_meromorphicAt M s (fun i j => hMM i j s)
  have hOriginalEvery (s₀ : ℂ) : ∀ᶠ s in 𝓝[≠] s₀, 1/2<s.re → s.im≠0 →
      ((J (W s : D) : V) : Q→ℂ) =ᵐ[μ] k s (β s) :=
    (hDetPunctured s₀).mono fun s hD hs hIm => (hRightEvery s hs hIm hD).2
  let R (s : ℂ) := originalCompleteFormResidualVector Γ (Λ s) ((W s : D),Fs s)
  have hMR : Meromorphic R := original_complete_form_residual_vector_meromorphic Γ Λ
    (fun s => (hΛ s).meromorphicAt) (fun s => (W s : D))
    (fun s => meromorphicAt_linear_test Z.subtypeL (hW s)) Fs hFs
  have hRRight : R =ᶠ[𝓝 a] 0 := by
    filter_upwards [hRightEq] with s hs
    apply ext_inner_left ℂ
    intro y
    rw [←original_complete_form_residual_eq_inner,Pi.zero_apply,inner_zero_right]
    exact hs y
  refine ⟨β,W,hβ,hW,fun s₀ => ?_,hOriginalEvery⟩
  filter_upwards [meromorphic_residual_eventually_zero R hMR a hRRight s₀] with s hs
  have h := original_graph_of_complete_form_residual_zero Γ hG (Λ s) (W s : D) (Fs s) fun y => by
    rw [original_complete_form_residual_eq_inner]
    change ⟪y,R s⟫_ℂ=0
    rw [hs,Pi.zero_apply,inner_zero_right]
  exact h

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
