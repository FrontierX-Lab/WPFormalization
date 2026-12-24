import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OutgoingGraphUniqueness
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MeromorphicResidualIdentity

/-! The scattering functional equation follows from cancellation of the
incoming modes and uniqueness on the genuine nonreal Laplacian graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

open Filter Set MeasureTheory Matrix
open scoped Topology MatrixGroups UpperHalfPlane ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.DenseCuspZero ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ
local notation "M" => Matrix (Fin C.count) (Fin C.count) ℂ

private theorem sum_scalar_cusp_forces
    (F : Fin C.count → V) (B : M) (b : Fin C.count → ℂ) :
    (∑ i,b i • (∑ k,B k i • F k)) = ∑ k,(B *ᵥ b) k • F k := by
  simp_rw [Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp only [mulVec,dotProduct,Finset.sum_smul,mul_comm]

/-- Cancellation between the two exact spectral parameters takes place in
one original self-adjoint graph at a nonreal right value. -/
theorem original_scattering_coefficients_mul_reflected_at_nonreal
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (s : ℂ) (hs : 1/2<s.re) (hIm : s.im≠0)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i, (F i (1-s) : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i (1-s) T)
    (B B' : M) (P P' : Fin C.count → V×V)
    (hPg : ∀ i, P i ∈ (laplacian Γ hG).graph)
    (hP'g : ∀ i, P' i ∈ (laplacian Γ hG).graph)
    (hP0 : ∀ i, (P i).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hP'0 : ∀ i, (P' i).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hP : ∀ j, (P j).2=(s*(1-s)) • (P j).1-F j s-∑ i,B i j • F i (1-s))
    (hP' : ∀ j, (P' j).2=((1-s)*(1-(1-s))) • (P' j).1-F j (1-s)-∑ i,B' i j • F i s) :
    B*B'=1 := by
  classical
  let A := laplacian Γ hG
  let K := originalZeroMeanAtlasSubspace Γ C hArea Y hDeep
  let eigenvalue := s*(1-s)
  have hEig : eigenvalue.im≠0 := by
    have h : eigenvalue.im=(1-2*s.re)*s.im := by
      simp only [eigenvalue,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
      ring
    rw [h]
    exact mul_ne_zero (by linarith) hIm
  have hOpp : (1-s).re<1/2 := by rw [Complex.sub_re,Complex.one_re]; linarith
  have hSwap : (1-s)*(1-(1-s))=eigenvalue := by unfold eigenvalue; ring
  ext k j
  let b (i : Fin C.count) := B' i j
  let coeff (i : Fin C.count) : ℂ := (1 : M) i j-(B*B') i j
  let x : V := (P' j).1-∑ i,b i • (P i).1
  have hx0 : x∈K := K.sub_mem (hP'0 j) (K.sum_mem fun i _ => K.smul_mem (b i) (hP0 i))
  have hCol : (B *ᵥ b) = fun i => (B*B') i j := by
    funext i
    simp only [mulVec,dotProduct,Matrix.mul_apply,b]
  have hForces : (∑ i,coeff i • F i (1-s)) = F j (1-s)-∑ i,(B*B') i j • F i (1-s) := by
    simp only [coeff,sub_smul,Finset.sum_sub_distrib,Matrix.one_apply]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have hxg : (x,eigenvalue • x-∑ i,coeff i • F i (1-s)) ∈ A.graph := by
    have hSum : (∑ i,b i • P i) ∈ A.graph := A.graph.sum_mem fun i _ => A.graph.smul_mem (b i) (hPg i)
    have hEq : P' j-(∑ i,b i • P i) = (x,eigenvalue • x-∑ i,coeff i • F i (1-s)) := by
      apply Prod.ext
      · simp only [Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,x]
      · simp only [Prod.snd_sub,Prod.snd_sum,Prod.smul_snd,hP,hP',hSwap,hForces,x]
        simp only [smul_sub,Finset.sum_sub_distrib,Finset.smul_sum]
        have hC (i : Fin C.count) : b i • (s*(1-s)) • (P i).1 = eigenvalue • b i • (P i).1 := smul_comm _ _ _
        have hS := sum_scalar_cusp_forces Γ C (fun i => F i (1-s)) B b
        rw [hCol] at hS
        simp only [Finset.smul_sum] at hS
        rw [hS]
        simp only [hC,b]
        abel
    exact hEq ▸ A.graph.sub_mem (hP'g j) hSum
  have hZero := original_outgoing_graph_zero_normalization Γ C hG hArea s hOpp hEig hT hYT hY hDeep
    (fun i => F i (1-s)) hF x hx0 coeff hxg
  have h := congrFun hZero k
  change (1:M) k j-(B*B') k j=0 at h
  exact (sub_eq_zero.mp h).symm

/-- Away from the isolated parameters the meromorphic coefficient matrix
has the exact original product equation at the reflected spectral value. -/
theorem original_scattering_coefficients_mul_reflected_eventually
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    {T Y : ℝ} (hT : ∀ i, C.height i<T) (hYT : T+1≤Y) (hY : 0<Y)
    (hDeep : 1/(2*Real.sinh (1/4))<Y)
    (F : Fin C.count → ℂ → V)
    (hF : ∀ i s, (F i s : Q→ℂ) =ᵐ[μ] explicitActualCuspForce Γ C i s T)
    (B : ℂ → M) (hB : ∀ i j, Meromorphic (fun s => B s i j))
    (P : ℂ → Fin C.count → V×V)
    (hGerm : ∀ s₀ : ℂ, ∀ᶠ s in 𝓝[≠] s₀, ∀ j, P s j ∈ (laplacian Γ hG).graph)
    (hZero : ∀ s j, (P s j).1 ∈ originalZeroMeanAtlasSubspace Γ C hArea Y hDeep)
    (hForce : ∀ s j, (P s j).2=(s*(1-s)) • (P s j).1-F j s-∑ i,B s i j • F i (1-s))
    (s₀ : ℂ) : (fun s => B s*B (1-s)) =ᶠ[𝓝[≠] s₀] 1 := by
  let a : ℂ := 1+Complex.I
  have haR : 1/2<a.re := by norm_num [a,Complex.add_re]
  have haI : a.im≠0 := by norm_num [a,Complex.add_im]
  have hReNear : ∀ᶠ s : ℂ in 𝓝 a, 1/2<s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds haR
  have hImNear : ∀ᶠ s : ℂ in 𝓝 a, s.im≠0 :=
    (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds haI
  have hGerm' : ∀ᶠ s in 𝓝[≠] a, ∀ j, P (1-s) j ∈ (laplacian Γ hG).graph := by
    let H := Homeomorph.subLeft (1:ℂ)
    have h := hGerm (1-a)
    rw [←show map H (𝓝[≠] a)=𝓝[≠] (1-a) from H.map_punctured_nhds_eq a,eventually_map] at h
    exact h
  have hAtA : (fun s => B s*B (1-s)) =ᶠ[𝓝[≠] a] 1 := by
    filter_upwards [hReNear.filter_mono nhdsWithin_le_nhds,hImNear.filter_mono nhdsWithin_le_nhds,
      hGerm a,hGerm'] with s hs hIm hG' hG''
    apply original_scattering_coefficients_mul_reflected_at_nonreal Γ C hG hArea s hs hIm
      hT hYT hY hDeep F (fun i => hF i (1-s)) (B s) (B (1-s)) (P s) (P (1-s))
      hG' hG'' (hZero s) (hZero (1-s)) (hForce s)
    have hs' : 1-(1-s)=s := by ring
    simpa only [hs'] using hForce (1-s)
  have hEach (i j : Fin C.count) : ∀ᶠ s in 𝓝[≠] s₀, (B s*B (1-s)) i j=(1:M) i j := by
    let f (z : ℂ) := (B z*B (1-z)) i j-(1:M) i j
    have hf (z : ℂ) : MeromorphicAt f z := by
      change MeromorphicAt (fun w => (B w*B (1-w)) i j-(1:M) i j) z
      apply MeromorphicAt.fun_sub _ (MeromorphicAt.const _ _)
      simp only [Matrix.mul_apply]
      exact MeromorphicAt.fun_sum fun k _ => (hB i k z).fun_mul
        ((hB k j (1-z)).comp_analyticAt (analyticAt_const.sub analyticAt_id))
    have hTop : meromorphicOrderAt f a = ⊤ := by
      apply meromorphicOrderAt_eq_top_iff.mpr
      filter_upwards [hAtA] with z hz
      change B z*B (1-z)=(1:M) at hz
      change (B z*B (1-z)) i j-(1:M) i j=0
      rw [hz,sub_self]
    have hM : MeromorphicOn f univ := fun s _ => hf s
    have h := meromorphicOrderAt_eq_top_iff.mp (hM.meromorphicOrderAt_eq_top_of_isPreconnected
      isPreconnected_univ (mem_univ a) (mem_univ s₀) hTop)
    filter_upwards [h] with s hs
    exact sub_eq_zero.mp hs
  have hAll : ∀ᶠ s in 𝓝[≠] s₀, ∀ i j, (B s*B (1-s)) i j=(1:M) i j :=
    (eventually_all).mpr fun i => (eventually_all).mpr fun j => hEach i j
  filter_upwards [hAll] with s hs
  exact Matrix.ext hs

#print axioms original_scattering_coefficients_mul_reflected_at_nonreal
#print axioms original_scattering_coefficients_mul_reflected_eventually

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
