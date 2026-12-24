import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalGreenMeasuredCompactPairing
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PhysicalKernelOperator
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreDensity
import Papers.WP.Proof.Spectral.CriticalMatching.Trials.CompactCoreRepresentatives

/-! The true compactly weighted original Green difference acts by its
literal kernel on every physical square-integrable vector. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace
open scoped NNReal UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.ActualOperator WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalTrials WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.FermiCollar

local instance (s : ℝ≥0) : DiscreteTopology (sourceGroup s) := literalNormalSourceFamily.discrete s
local instance (s : ℝ≥0) : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s

set_option maxHeartbeats 2500000 in
-- The exact compact Green pairing is extended from the dense original graph.
/-- The signed continuous compactly weighted kernel acts on every
vector whenever its original compact graph pairings agree. -/
theorem actual_compact_weight_kernel_operator_of_pairing
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (R : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ)
    (K : OrbitSurface Γ → OrbitSurface Γ → ℂ) (hK : Continuous (Function.uncurry K))
    (hPairGreen : ∀ (u v : OrbitSurface Γ → ℂ) (hu : Continuous u) (hv : Continuous v)
        (huK : HasCompactSupport u) (hvK : HasCompactSupport v) (M : ℝ),
      (∀ x, ‖u x‖ ≤ M) →
      inner ℂ ((hv.memLp_of_hasCompactSupport hvK).toLp v)
        (R ((hu.memLp_of_hasCompactSupport huK).toLp u)) =
        ∫ x, conj (v x) * (∫ y, K x y * u y ∂OrbitSurface.area Γ) ∂OrbitSurface.area Γ)
    (ψ : OrbitSurface Γ → ℝ) (hψ : Continuous ψ) (hψK : HasCompactSupport ψ)
    (J : ActualPDE.L2Space Γ →L[ℂ] ActualPDE.L2Space Γ) (hJ : J.adjoint = J)
    (hRead : ∀ f : ActualPDE.L2Space Γ, J f =ᵐ[OrbitSurface.area Γ] fun x => (ψ x : ℂ) * f x) :
    ∀ f : ActualPDE.L2Space Γ, J (R (J f)) =ᵐ[OrbitSurface.area Γ]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂OrbitSurface.area Γ := by
  let X := OrbitSurface Γ
  let μ := OrbitSurface.area Γ
  let H := ActualPDE.L2Space Γ
  let F (p : X × X) := (ψ p.1 : ℂ) * K p.1 p.2 * (ψ p.2 : ℂ)
  have hFC : Continuous F := ((Complex.continuous_ofReal.comp (hψ.comp continuous_fst)).mul
    hK).mul (Complex.continuous_ofReal.comp (hψ.comp continuous_snd))
  obtain ⟨M,hM⟩ := ((hψK.prod hψK).image hK.norm).bddAbove
  have hBound (x y : X) : ‖F (x,y)‖ ≤ ‖max 0 M * ψ x‖ * ‖ψ y‖ := by
    by_cases hx : x ∈ tsupport ψ
    · by_cases hy : y ∈ tsupport ψ
      · have hxy : ‖K x y‖ ≤ max 0 M := (hM ⟨(x,y),⟨hx,hy⟩,rfl⟩).trans (le_max_right _ _)
        rw [show F (x,y) = (ψ x : ℂ) * K x y * (ψ y : ℂ) from rfl]
        simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (le_max_left 0 M)]
        rw [mul_comm (max 0 M)]
        gcongr
      · simp only [F,image_eq_zero_of_notMem_tsupport hy,Complex.ofReal_zero,mul_zero,
          norm_zero]
        positivity
    · simp only [F,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero,zero_mul,
        norm_zero]
      positivity
  have hMem : MemLp ψ 2 μ := hψ.memLp_of_hasCompactSupport hψK
  have hMemM : MemLp (fun x => max 0 M * ψ x) 2 μ := by
    change MemLp (max 0 M • ψ) 2 μ
    exact hMem.const_smul _
  obtain ⟨_,_,L,hL⟩ := exists_physical_product_kernel_operator μ μ F hFC.measurable
    (fun x => max 0 M * ψ x) ψ hMemM hMem hBound
  let C := (compactCoreGraph Γ).map (LinearMap.fst ℂ H H)
  have hDense : Dense (C : Set H) := compactCoreGraph_dense_proved Γ
  have hRepresent (f : H) (hf : f ∈ C) :
      ∃ u : X → ℂ, ∃ hu : Continuous u, ∃ huK : HasCompactSupport u,
        f = (hu.memLp_of_hasCompactSupport huK).toLp u := by
    obtain ⟨p,hp,hpf⟩ := hf
    obtain ⟨a,b,ha,hb,haK,_,haP,_⟩ := (compactCoreGraph_mem_iff Γ p).mp hp
    refine ⟨a,actual_complex_surface_continuous Γ a (ha.1.of_le (by simp)),haK,?_⟩
    exact hpf.symm.trans haP.symm
  have hPair (f g : H) (hf : f ∈ C) (hg : g ∈ C) :
      inner ℂ g (L f) = inner ℂ g (J (R (J f))) := by
    obtain ⟨u,hu,huK,hfu⟩ := hRepresent f hf
    obtain ⟨v,hv,hvK,hgv⟩ := hRepresent g hg
    let u' (x : X) : ℂ := (ψ x : ℂ) * u x
    let v' (x : X) : ℂ := (ψ x : ℂ) * v x
    have huC : Continuous u' := (Complex.continuous_ofReal.comp hψ).mul hu
    have hvC : Continuous v' := (Complex.continuous_ofReal.comp hψ).mul hv
    have hu'K : HasCompactSupport u' := huK.mul_left
    have hv'K : HasCompactSupport v' := hvK.mul_left
    have hJF : J f = (huC.memLp_of_hasCompactSupport hu'K).toLp u' := by
      apply Lp.ext
      rw [hfu]
      filter_upwards [hRead ((hu.memLp_of_hasCompactSupport huK).toLp u),
        (hu.memLp_of_hasCompactSupport huK).coeFn_toLp,
        (huC.memLp_of_hasCompactSupport hu'K).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    have hJG : J g = (hvC.memLp_of_hasCompactSupport hv'K).toLp v' := by
      apply Lp.ext
      rw [hgv]
      filter_upwards [hRead ((hv.memLp_of_hasCompactSupport hvK).toLp v),
        (hv.memLp_of_hasCompactSupport hvK).coeFn_toLp,
        (hvC.memLp_of_hasCompactSupport hv'K).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁,h₂,h₃]
    obtain ⟨m,hm⟩ := (hu'K.image huC.norm).bddAbove
    have hU (x : X) : ‖u' x‖ ≤ max 0 m := by
      by_cases hx : x ∈ tsupport u'
      · exact (hm ⟨x,hx,rfl⟩).trans (le_max_right _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
        exact le_max_left _ _
    have hG := hPairGreen u' v' huC hvC hu'K hv'K (max 0 m) hU
    rw [show inner ℂ g (J (R (J f))) = inner ℂ (J g) (R (J f)) from by
      rw [← ContinuousLinearMap.adjoint_inner_right,hJ],hJF,hJG]
    rw [hG,MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    have hvLp : MemLp v 2 μ := hv.memLp_of_hasCompactSupport hvK
    have huLp : MemLp u 2 μ := hu.memLp_of_hasCompactSupport huK
    have hV := hvLp.coeFn_toLp
    have hU' := huLp.coeFn_toLp
    rw [← hgv] at hV
    rw [← hfu] at hU'
    filter_upwards [hL f,hV] with x hx hvx
    rw [hx,hvx,RCLike.inner_apply,mul_comm]
    change conj (v x) * (∫ y, F (x,y) * f y ∂μ) =
      conj (v' x) * (∫ y, K x y * u' y ∂μ)
    have hA : (∫ y, F (x,y) * f y ∂μ) = (ψ x : ℂ) * ∫ y, K x y * u' y ∂μ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hU'] with y hy
      rw [hy]
      simp only [F,u']
      ring
    rw [hA]
    simp only [v',map_mul,Complex.conj_ofReal]
    ring
  have hEq (f : H) (hf : f ∈ C) : L f = J (R (J f)) := by
    apply ext_inner_left ℂ
    intro g
    exact congrFun (Continuous.ext_on hDense (continuous_id.inner continuous_const)
      (continuous_id.inner continuous_const) (fun g hg => hPair f g hf hg)) g
  have hFull := Continuous.ext_on hDense L.continuous
    (J.continuous.comp (R.continuous.comp J.continuous)) (fun f hf => hEq f hf)
  intro f
  have he : L f = J (R (J f)) := congrFun hFull f
  change J (R (J f)) =ᵐ[μ] _
  rw [← he]
  exact hL f

set_option maxHeartbeats 2500000 in
/-- After multiplication on both sides by the same actual compact
cutoff, the entire original signed resolvent difference has its original
Bochner kernel on all of the physical Hilbert space. -/
theorem actual_compact_weight_green_operator
    (s : ℝ≥0) (r w : ℝ) (hr : 1 < r) (hw : 1 < w) (c : ℂ)
    (P : ℝ → ℂ) (hP : P = Function.update (fun d : ℝ =>
      freeHyperbolicGreenProfile (r : ℂ) d - freeHyperbolicGreenProfile (w : ℂ) d) 0 c)
    (hK : Continuous (Function.uncurry (orbitRegularizedGreenDifferenceKernel (sourceGroup s) P)))
    (ψ : OrbitSurface (sourceGroup s) → ℝ) (hψ : Continuous ψ) (hψK : HasCompactSupport ψ)
    (J : ActualPDE.L2Space (sourceGroup s) →L[ℂ] ActualPDE.L2Space (sourceGroup s))
    (hJ : J.adjoint = J)
    (hRead : ∀ f : ActualPDE.L2Space (sourceGroup s), J f =ᵐ[OrbitSurface.area (sourceGroup s)]
      fun x => (ψ x : ℂ) * f x) :
    let Γ := sourceGroup s
    let μ := OrbitSurface.area Γ
    let R := literalSourceSphericalGreen s r hr - literalSourceSphericalGreen s w hw
    let K := orbitRegularizedGreenDifferenceKernel Γ P
    ∀ f : ActualPDE.L2Space Γ, J (R (J f)) =ᵐ[μ]
      fun x => ∫ y, (ψ x : ℂ) * K x y * (ψ y : ℂ) * f y ∂μ := by
  dsimp only
  let Γ := sourceGroup s
  let ρ := OrbitSurface.area Γ
  let R := literalSourceSphericalGreen s r hr - literalSourceSphericalGreen s w hw
  let K := orbitRegularizedGreenDifferenceKernel Γ P
  have hMP : MeasurePreserving id ρ (ρ.restrict univ) := by
    rw [Measure.restrict_univ]
    exact MeasurePreserving.id _
  apply actual_compact_weight_kernel_operator_of_pairing Γ R K hK _ ψ hψ hψK J hJ hRead
  intro u v hu hv huK hvK M hM
  exact actual_original_signed_green_pairing_measured_cells s r w hr hw c P hP hK
    ρ ρ id id univ univ MeasurableSet.univ MeasurableSet.univ hMP hMP
    u v hu hv huK hvK (by simp) (by simp) u v
    (Eventually.of_forall fun _ => rfl) (Eventually.of_forall fun _ => rfl) M hM

end WP.V5.Spectral.SchulzeExact
