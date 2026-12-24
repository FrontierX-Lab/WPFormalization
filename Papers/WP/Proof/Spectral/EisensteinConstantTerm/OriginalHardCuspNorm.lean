import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalHardCuspSeam
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! The real physical hard truncation has exactly the norm obtained by
subtracting the smooth cusp constant-mode seam. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Filter Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate Interval InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving ActualOperator
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

variable [hFinite : IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
include hFinite

/-- The hard truncated original column is in L². Its full physical norm
is the actual smooth graph norm minus the finite physical seam mass. -/
theorem original_sharply_truncated_column_norm
    (E : Fin C.count→ℂ→Q→ℂ) (j : Fin C.count) (s : ℂ) {T : ℝ}
    (hT : ∀ i,C.height i<T) (v : V) (U : Q→ℂ) (hU : Continuous U)
    (hUr : U=ᵐ[μ] (v:Q→ℂ))
    (hE : ∀ p,E j s p=U p+originalIncomingCuspWave Γ C j s T p+
      ∑ i,scatteringMatrix Γ C E s i j*originalIncomingCuspWave Γ C i (1-s) T p) :
    let a (i : Fin C.count) : ℂ := if i=j then 1 else 0
    let b (i : Fin C.count) := scatteringMatrix Γ C E s i j
    let ξ (y : ℝ) := 1-Real.smoothTransition (y-T)
    let M (i : Fin C.count) := maassSelbergHeightWaves s (a i) (b i)
    (∀ i y (hy : y∈Icc T (T+1)), (∫ x in Icc (0:ℝ) 1,U (Cusps.horocyclePoint Γ (C.scaling i) x
      ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩))=(ξ y:ℂ)*M i y) →
    MemLp (originalSharpEisenstein Γ C E j s T) 2 μ ∧
      (↑(∫ p,‖originalSharpEisenstein Γ C E j s T p‖^2 ∂μ : ℝ):ℂ) =
        ⟪v,v⟫_ℂ-∑ i, ∫ y in T..T+1,
          ((ξ y)^2*(1/y^2):ℝ) • (conj (M i y)*M i y) := by
  classical
  intro a b ξ M hMean
  let e (i : Fin C.count) := originalHardCuspSeam s (a i) (b i) T
  let d (i : Fin C.count) := cuspProfile Γ C i (e i)
  let W (p : Q) := ∑ i,d i p
  have he₀ (i : Fin C.count) (y : ℝ) (hy : y≤T) : e i y=0 :=
    indicator_of_notMem (fun h : y∈Ioc T (T+1) => (not_lt_of_ge hy) h.1) _
  have heZ (i : Fin C.count) (y : ℝ) (hy : y∉Icc T (T+1)) : e i y=0 :=
    indicator_of_notMem (fun h : y∈Ioc T (T+1) => hy ⟨h.1.le,h.2⟩) _
  have he (i : Fin C.count) : Measurable (e i) :=
    original_hard_cusp_seam_measurable s (a i) (b i) T
  have hd (i : Fin C.count) : Measurable (d i) :=
    original_cusp_profile_measurable Γ C i _ (he i) (hT i) (he₀ i)
  have hW : Measurable W := Finset.measurable_sum _ fun i _ => hd i
  have hL (i : Fin C.count) : MemLp (d i) 2 μ :=
    original_hard_cusp_seam_memLp Γ C i s (a i) (b i) (hT i)
  let dV (i : Fin C.count) : V := (hL i).toLp (d i)
  let D : V := ∑ i,dV i
  have hD : (D:Q→ℂ)=ᵐ[μ] W := by
    apply (Lp.coeFn_fun_finsetSum Finset.univ dV).trans
    filter_upwards [eventually_all.mpr fun i => (hL i).coeFn_toLp] with p hp
    exact Finset.sum_congr rfl (fun i _ => hp i)
  have hHor (i k : Fin C.count) (x : ℝ) (hx : x∈Ico (0:ℝ) 1)
      (y : {y : ℝ // 0<y}) (hy : C.height i<y.val) :
      d k (Cusps.horocyclePoint Γ (C.scaling i) x y)= if k=i then e i y.val else 0 := by
    by_cases hk : k=i
    · subst k
      rw [if_pos rfl]
      exact cuspProfile_deep_horocycle Γ C i _ (hT i) (he₀ i) x y hy
    · rw [if_neg hk]
      apply cuspProfile_zero_of_outside_native_tail Γ C k _ (hT k) (he₀ k)
      intro hK
      have hI : Cusps.horocyclePoint Γ (C.scaling i) x y∈range
          (Cusps.tailMap Γ (C.scaling i) (C.height i) (C.height_pos i)) :=
        ⟨⟨(x,y.val),hx,hy⟩,rfl⟩
      exact Set.disjoint_left.mp (C.disjoint i k (Ne.symm hk)) hI hK
  have hMeanD (i : Fin C.count) (y : ℝ) (hy : y∈Icc T (T+1)) :
      (∫ x in Icc (0:ℝ) 1,W (Cusps.horocyclePoint Γ (C.scaling i) x
        ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩))=e i y := by
    rw [integral_Icc_eq_integral_Ioc,←integral_Ico_eq_integral_Ioc]
    have ht (x : ℝ) (hx : x∈Ico (0:ℝ) 1) :
        W (Cusps.horocyclePoint Γ (C.scaling i) x
          ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩)=e i y := by
      let yy : {z : ℝ // 0<z} := ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩
      change (∑ k,d k (Cusps.horocyclePoint Γ (C.scaling i) x yy))=e i y
      have hP (k : Fin C.count) := hHor i k x hx yy (show C.height i<yy.val from (hT i).trans_le hy.1)
      simp_rw [hP]
      simp [yy]
    rw [setIntegral_congr_fun measurableSet_Ico ht,integral_const]
    simp
  let S (i : Fin C.count) (y : ℝ) := ((ξ y)^2*(1/y^2):ℝ) • (conj (M i y)*M i y)
  have hMom (i : Fin C.count) : ⟪v,dV i⟫_ℂ=∫ y in T..T+1,S i y := by
    rw [original_physical_cusp_inner_measurable_band_mean Γ C i (hT i) v (dV i) U hU.measurable hUr
      (e i) (he i) (heZ i) (hL i).coeFn_toLp _ (hMean i),
      intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    have hRow : e i y=(ξ y:ℂ)*M i y := by
      simp [e,originalHardCuspSeam,hy,ξ,M]
    rw [hRow]
    simp only [map_mul,Complex.conj_ofReal,Complex.real_smul,S]
    push_cast
    ring
  have hMomD (i : Fin C.count) : ⟪D,dV i⟫_ℂ=∫ y in T..T+1,S i y := by
    rw [original_physical_cusp_inner_measurable_band_mean Γ C i (hT i) D (dV i) W hW hD.symm
      (e i) (he i) (heZ i) (hL i).coeFn_toLp _ (hMeanD i),
      intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy
    dsimp only
    have hRow : e i y=(ξ y:ℂ)*M i y := by
      simp [e,originalHardCuspSeam,hy,ξ,M]
    rw [hRow]
    simp only [map_mul,Complex.conj_ofReal,Complex.real_smul,S]
    push_cast
    ring
  have hVD : ⟪v,D⟫_ℂ=∑ i,∫ y in T..T+1,S i y := by
    change ⟪v,∑ i,dV i⟫_ℂ=∑ i,∫ y in T..T+1,S i y
    rw [inner_sum]
    exact Finset.sum_congr rfl (fun i _ => hMom i)
  have hDD : ⟪D,D⟫_ℂ=∑ i,∫ y in T..T+1,S i y := by
    conv_lhs => rw [show D=(∑ i,dV i) from rfl]
    rw [inner_sum]
    exact Finset.sum_congr rfl (fun i _ => hMomD i)
  have hDV : ⟪D,v⟫_ℂ=⟪D,D⟫_ℂ := by
    rw [←inner_conj_symm D v,hVD,←hDD,inner_conj_symm]
  have hExact (p : Q) : originalSharpEisenstein Γ C E j s T p=U p-W p := by
    unfold originalSharpEisenstein
    rw [hE p]
    have hWexact : W p=(originalHardCuspWave Γ C j s T p-originalIncomingCuspWave Γ C j s T p)+
        ∑ i,b i*(originalHardCuspWave Γ C i (1-s) T p-originalIncomingCuspWave Γ C i (1-s) T p) := by
      unfold W d e
      simp_rw [original_hard_cusp_wave_difference Γ C _ _ _ _ (hT _) p]
      rw [Finset.sum_add_distrib]
      simp [a,ite_mul,Finset.sum_ite_eq']
    rw [hWexact]
    simp_rw [mul_sub,Finset.sum_sub_distrib,b]
    ring
  have hRep : originalSharpEisenstein Γ C E j s T =ᵐ[μ] (↑(v-D : V):Q→ℂ) := by
    filter_upwards [hUr,hD,Lp.coeFn_sub v D] with p hp hDp hvp
    rw [hExact p,hp,←hDp,hvp]
    rfl
  have hVlp : MemLp (↑(v-D : V):Q→ℂ) 2 μ := Lp.memLp (v-D)
  have hS : MemLp (originalSharpEisenstein Γ C E j s T) 2 μ := (memLp_congr_ae hRep).mpr hVlp
  have hVec : hS.toLp (originalSharpEisenstein Γ C E j s T)=v-D :=
    Lp.ext (hS.coeFn_toLp.trans hRep)
  refine ⟨hS,?_⟩
  rw [←complexLp_norm_sq_eq_integral hS,hVec,Complex.ofReal_pow]
  calc
    (‖v-D‖:ℂ)^2 = ⟪v-D,v-D⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v-D)).symm
    _ = _ := by
      simp only [inner_sub_left,inner_sub_right,hDV,hVD]
      ring

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
