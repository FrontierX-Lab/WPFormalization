import Papers.WP.Proof.Spectral.EisensteinResidue.ActualResidueLimit
import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalConstantMode
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.GraphHorocycleAverage
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringReality

/-! The original residue coefficient is read at height one and on every
physical cusp tail by the same actual analytic graph vector. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000

open Filter Set MeasureTheory
open scoped Topology MatrixGroups UpperHalfPlane ENNReal ContDiff ComplexConjugate

namespace WP.V5.Stage1.RegularizedHeat.EisensteinResidue

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualOperator.H Γ

private theorem actual_cusp_horocycle_continuous (i : Fin C.count) (y : {y : ℝ // 0<y}) :
    Continuous (fun t => Cusps.horocyclePoint Γ (C.scaling i) t y) := by
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (isometry_smul ℍ (C.scaling i)).continuous.comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  exact Complex.continuous_ofReal.add continuous_const

private theorem height_power_analyticAt (y : ℝ) (hy : 0<y) (s : ℂ) :
    AnalyticAt ℂ (fun z => (y:ℂ)^z) s := by
  simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')]
  rw [show (fun z : ℂ => Complex.exp (Complex.log (y:ℂ)*z)) =
    (fun z : ℂ => NormedSpace.exp (Complex.log (y:ℂ)*z)) by funext z; rw [Complex.exp_eq_exp_ℂ]]
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp (analyticAt_const.mul analyticAt_id)

/-- The scaled height-one original scattering entry and the decaying
physical cusp means of its true residue have identical coefficient. -/
theorem exists_original_residue_horocycle_coefficient
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) {T : ℝ} (hT : C.height j<T)
    (hCut : ∀ z (t : ℝ), t∈Icc 0 1 → originalIncomingCuspWave Γ C j z T
      (Cusps.horocyclePoint Γ (C.scaling i) t ⟨1,by norm_num⟩)=0)
    (σ : ℝ) (hσ : 1/2<σ)
    (U : ℂ → V×V) (hU : AnalyticAt ℂ U (σ:ℂ))
    (u : Q→ℂ) (hu : Continuous u) (huAe : u=ᵐ[μ] ((U (σ:ℂ)).1 : Q→ℂ))
    (hU₀ : U (σ:ℂ)∈(laplacian Γ hG).graph)
    (hNear : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 → U s∈(laplacian Γ hG).graph ∧
      ((U s).1 : Q→ℂ) =ᵐ[μ] (s-(σ:ℂ)) • (E j s-originalIncomingCuspWave Γ C j s T)) :
    ∃ g : ℂ→ℂ, AnalyticAt ℂ g (σ:ℂ) ∧
      (∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 → (s-(σ:ℂ))*scatteringMatrix Γ C E s i j=g s) ∧
      conj (g (σ:ℂ))=g (σ:ℂ) ∧
      ∀ (y : ℝ) (hy : C.height i<y),
        (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) t ⟨y,(C.height_pos i).trans hy⟩)) =
          g (σ:ℂ)*(y:ℂ)^(1-(σ:ℂ)) := by
  classical
  let A := laplacian Γ hG
  let Y := max (T+1) (C.height i+1)
  have hI : C.height i<Y := (lt_add_one _).trans_le (le_max_right _ _)
  have hY : 0<Y := (C.height_pos i).trans hI
  obtain ⟨M,_,hMode⟩ := exists_original_right_physical_constant_mode Γ C hG hArea E hE i j
    hT hI (le_max_left _ _) hY
  let one : {y : ℝ // 0<y} := ⟨1,by norm_num⟩
  have hL (y : {y : ℝ // 0<y}) := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y
  choose L hL using hL
  have hExt (y : {y : ℝ // 0<y}) := exists_extension_norm_eq A.graph (L y)
  choose K hK _ using hExt
  have hEval (y : {y : ℝ // 0<y}) (w : V×V) (hw : w∈A.graph) (v : Q→ℂ)
      (hv : Continuous v) (hvae : v=ᵐ[μ] (w.1 : Q→ℂ)) :
      K y w = ∫ t in Icc (0:ℝ) 1,v (Cusps.horocyclePoint Γ (C.scaling i) t y) :=
    (hK y ⟨w,hw⟩).trans (hL y ⟨w,hw⟩ v hv hvae)
  have hRI : ∀ᶠ s in 𝓝[≠] (σ:ℂ), 1/2<s.re := by
    have hS : ∀ᶠ s in 𝓝 (σ:ℂ), 1/2<s.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hσ)
    exact hS.filter_mono nhdsWithin_le_nhds
  have hVar (y : {y : ℝ // 0<y}) : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 →
      K y (U s)=(s-(σ:ℂ))*
        ((∫ t in Icc (0:ℝ) 1,E j s (Cusps.horocyclePoint Γ (C.scaling i) t y))-
         ∫ t in Icc (0:ℝ) 1,originalIncomingCuspWave Γ C j s T (Cusps.horocyclePoint Γ (C.scaling i) t y)) := by
    filter_upwards [hNear,hRI] with s hs hr hi
    obtain ⟨hG',hAE⟩ := hs hi
    obtain ⟨hE',_,_⟩ := original_eisenstein_nonreal_right_smooth Γ C j hG E hE hArea s hr hi hT
    let b := originalIncomingCuspWave Γ C j s T
    have he := continuous_of_zeroExtendedLift_continuousOn Γ hE'.continuousOn
    have hb := continuous_of_zeroExtendedLift_continuousOn Γ
      (original_incoming_cusp_wave_smooth Γ C j s hT).continuousOn
    have ho := actual_cusp_horocycle_continuous Γ C i y
    have h := hEval y (U s) hG' _ ((he.sub hb).const_smul _) hAE.symm
    rw [h]
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,integral_const_mul]
    have heI : IntegrableOn (fun t => E j s (Cusps.horocyclePoint Γ (C.scaling i) t y)) (Icc (0:ℝ) 1) :=
      (he.comp ho).continuousOn.integrableOn_Icc
    have hbI : IntegrableOn (fun t => b (Cusps.horocyclePoint Γ (C.scaling i) t y)) (Icc (0:ℝ) 1) :=
      (hb.comp ho).continuousOn.integrableOn_Icc
    rw [MeasureTheory.integral_sub heI hbI]
  let δ : ℂ := if i=j then 1 else 0
  let g (s : ℂ) := K one (U s)-(s-(σ:ℂ))*δ
  have hg : AnalyticAt ℂ g (σ:ℂ) := ((K one).analyticAt (U (σ:ℂ))).comp hU |>.sub
    ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)
  have hOne : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 →
      (s-(σ:ℂ))*scatteringMatrix Γ C E s i j=g s ∧ scatteringMatrix Γ C E s i j=M s := by
    filter_upwards [hVar one,hRI] with s hs hr hi
    have hb : (∫ t in Icc (0:ℝ) 1,originalIncomingCuspWave Γ C j s T
        (Cusps.horocyclePoint Γ (C.scaling i) t one))=0 :=
      (setIntegral_congr_fun measurableSet_Icc fun t ht => hCut s t ht).trans (by simp)
    have h := hs hi
    rw [hb,sub_zero] at h
    have hM := hMode s hr hi one
    simp only [one,Complex.ofReal_one,Complex.one_cpow,mul_one] at hM
    have hPhi : scatteringMatrix Γ C E s i j=M s := by
      unfold scatteringMatrix
      rw [hM]
      abel
    refine ⟨?_,hPhi⟩
    unfold g scatteringMatrix δ
    rw [h]
    ring
  let γ (t : ℝ) := (σ:ℂ)+(t:ℂ)*Complex.I
  have hγ := upper_imaginary_segment_tendsto σ
  let H := Complex.conjCLE.toHomeomorph
  have hConj : Tendsto (fun s : ℂ => conj s) (𝓝[≠] (σ:ℂ)) (𝓝[≠] (σ:ℂ)) := by
    change map H (𝓝[≠] (σ:ℂ)) ≤ 𝓝[≠] (σ:ℂ)
    rw [H.map_punctured_nhds_eq,show H (σ:ℂ)=(σ:ℂ) from Complex.conj_ofReal σ]
  have hGammaIm (t : ℝ) (ht : 0<t) : (γ t).im≠0 := by
    simpa [γ,Complex.add_im,Complex.mul_im] using ht.ne'
  have hGright : Tendsto g (𝓝[≠] (σ:ℂ)) (𝓝 (g (σ:ℂ))) := hg.continuousAt.continuousWithinAt
  have hReal : conj (g (σ:ℂ))=g (σ:ℂ) := by
    have hg₁ := hGright.comp hγ
    have hg₂ := (Complex.continuous_conj.tendsto (g (σ:ℂ))).comp (hGright.comp (hConj.comp hγ))
    apply tendsto_nhds_unique_of_eventuallyEq hg₂ hg₁
    filter_upwards [hγ.eventually hOne,(hConj.comp hγ).eventually hOne,self_mem_nhdsWithin] with t ht ht' hp
    have hIm := hGammaIm t hp
    have hIm' : (conj (γ t)).im≠0 := by simpa only [Complex.conj_im,neg_ne_zero] using hIm
    have hRe : 1/2<(γ t).re := by simpa [γ,Complex.add_re,Complex.mul_re] using hσ
    have hΦ : conj (scatteringMatrix Γ C E (conj (γ t)) i j)=scatteringMatrix Γ C E (γ t) i j := by
      unfold scatteringMatrix
      rw [map_sub,←integral_conj]
      simp only [original_eisenstein_nonreal_right_conj Γ C j hG E hE hArea _ hRe hIm]
      split_ifs <;> simp
    have hPlus : (γ t-(σ:ℂ))*scatteringMatrix Γ C E (γ t) i j=g (γ t) := (ht hIm).1
    have hMinus : (conj (γ t)-(σ:ℂ))*scatteringMatrix Γ C E (conj (γ t)) i j=g (conj (γ t)) :=
      (ht' hIm').1
    have hBoth := congrArg (starRingEnd ℂ) hMinus
    simp only [map_mul,map_sub,Complex.conj_ofReal,Complex.conj_conj,hΦ] at hBoth
    exact hBoth.symm.trans hPlus
  refine ⟨g,hg,hOne.mono (fun _ h hi => (h hi).1),hReal,?_⟩
  intro y hy
  let yy : {y : ℝ // 0<y} := ⟨y,(C.height_pos i).trans hy⟩
  let G (s : ℂ) := g s*(y:ℂ)^(1-s)+(s-(σ:ℂ))*
    (δ*(y:ℂ)^s-(if i=j then incomingCuspRadialProfile s T y else 0))
  have hYw (s : ℂ) : AnalyticAt ℂ (fun z => (y:ℂ)^z) s := height_power_analyticAt y yy.property s
  have hC (s : ℂ) : AnalyticAt ℂ (fun z => if i=j then incomingCuspRadialProfile z T y else 0) s := by
    by_cases hij : i=j
    · simp only [hij,ite_true,incomingCuspRadialProfile]
      exact analyticAt_const.mul (hYw s)
    · simp only [hij,ite_false]
      exact analyticAt_const
  have hG_A : AnalyticAt ℂ G (σ:ℂ) :=
    (hg.mul ((hYw (1-(σ:ℂ))).comp (analyticAt_const.sub analyticAt_id))).add
      ((analyticAt_id.sub analyticAt_const).mul ((analyticAt_const.mul (hYw _)).sub (hC _)))
  have hB : ∀ᶠ s in 𝓝[≠] (σ:ℂ), s.im≠0 → K yy (U s)=G s := by
    filter_upwards [hVar yy,hOne,hRI] with s hV hO hR hIm
    have h := hV hIm
    rw [hMode s hR hIm yy,original_actual_cutoff_horocycle_average Γ C i j s hT yy hy] at h
    rw [h]
    change _=g s*(y:ℂ)^(1-s)+(s-(σ:ℂ))*
      (δ*(y:ℂ)^s-(if i=j then incomingCuspRadialProfile s T y else 0))
    rw [←(hO hIm).1,(hO hIm).2]
    by_cases hij : i=j <;> simp [δ,hij] <;> ring
  have hA' : Tendsto (fun s => K yy (U s)) (𝓝[≠] (σ:ℂ)) (𝓝 (K yy (U (σ:ℂ)))) :=
    (((K yy).analyticAt (U (σ:ℂ))).comp hU).continuousAt.continuousWithinAt
  have hC' : Tendsto G (𝓝[≠] (σ:ℂ)) (𝓝 (G (σ:ℂ))) := hG_A.continuousAt.continuousWithinAt
  have hSame := tendsto_nhds_unique_of_eventuallyEq (hA'.comp hγ) (hC'.comp hγ) (by
    filter_upwards [hγ.eventually hB,self_mem_nhdsWithin] with t hm ht
    exact hm (hGammaIm t ht))
  rw [hEval yy (U (σ:ℂ)) hU₀ u hu huAe] at hSame
  simpa only [G,sub_self,zero_mul,add_zero] using hSame

#print axioms exists_original_residue_horocycle_coefficient

end WP.V5.Stage1.RegularizedHeat.EisensteinResidue
