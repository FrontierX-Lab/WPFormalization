import Papers.WP.Proof.Spectral.V5ActualLaplacian
import Math.Analysis.ComplexModulus.SmoothApproximation
import Papers.WP.Proof.Geometry.ActualWeakGradient.ActualC1FormEnergy
import Papers.WP.Proof.Spectral.CriticalMatching.MarkedQuotientTransport.ActualLaplacianDescent
import Papers.WP.Proof.Spectral.PositiveGround.BottomEigenform
import Math.Analysis.ComplexModulus.L2Approximation
import Papers.WP.Proof.Spectral.ModelSpectrum.PartialEigenspaceUniqueness
import Papers.WP.Proof.Spectral.OriginalRayleigh.DomainEnergy
import Papers.WP.Proof.Spectral.V5LaplacianClassicalBridges
import Math.Analysis.Superharmonic.StrongMinimum
import Papers.WP.Proof.Spectral.ActualLaplacian.NativeEigenspaceIdentification

/-! Smooth modulus approximants preserve actual compact supports and
contract the literal original hyperbolic gradient energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.PositiveGround

open WP.Analysis

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

def complexSmoothModulus (ε : ℝ) (z : ℂ) : ℂ := (smoothModulus ε z : ℂ)

theorem contDiff_complexSmoothModulus {ε : ℝ} (hε : 0 < ε) (n : ℕ∞) :
    ContDiff ℝ n (complexSmoothModulus ε) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_smoothModulus hε n)

theorem norm_fderiv_complexSmoothModulus_apply_le {ε : ℝ} (hε : 0 < ε) (z v : ℂ) :
    ‖fderiv ℝ (complexSmoothModulus ε) z v‖ ≤ ‖v‖ := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp z
    (((contDiff_smoothModulus hε 1).differentiable (by decide) z).hasFDerivAt)
  have hd : HasFDerivAt (complexSmoothModulus ε) _ z := h
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  exact norm_fderiv_smoothModulus_apply_le hε z v

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem zeroExtendedLift_complexSmoothModulus {ε : ℝ} (hε : 0 < ε)
    (u : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (complexSmoothModulus ε ∘ u) =
      complexSmoothModulus ε ∘ ActualPDE.zeroExtendedLift Γ u := by
  funext z
  by_cases hz : 0 < z.im
  · simp [ActualPDE.zeroExtendedLift,hz,Function.comp_apply]
  · simp [ActualPDE.zeroExtendedLift,hz,Function.comp_apply,complexSmoothModulus,smoothModulus_zero hε]

theorem actual_smoothModulus_smooth {ε : ℝ} (hε : 0 < ε)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    ActualPDE.IsSmoothSquareIntegrable Γ (complexSmoothModulus ε ∘ u) := by
  have hC := contDiff_complexSmoothModulus hε ⊤
  refine ⟨?_,?_⟩
  · rw [zeroExtendedLift_complexSmoothModulus Γ hε]
    exact hC.comp_contDiffOn hu.1
  · exact hu.2.of_le (hC.continuous.comp_aestronglyMeasurable hu.2.aestronglyMeasurable)
      (Eventually.of_forall fun a => by
        change ‖((smoothModulus ε (u a) : ℝ) : ℂ)‖ ≤ ‖u a‖
        simpa only [Complex.norm_of_nonneg (smoothModulus_nonneg hε (u a))] using
          smoothModulus_le_norm hε (u a))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem actual_smoothModulus_hasCompactSupport {ε : ℝ} (hε : 0 < ε)
    (u : ActualPDE.Surface Γ → ℂ) (hu : HasCompactSupport u) :
    HasCompactSupport (complexSmoothModulus ε ∘ u) := by
  apply hu.mono'
  intro x hx
  apply subset_tsupport
  change u x ≠ 0
  intro he
  apply hx
  simp [Function.comp_apply,he,complexSmoothModulus,smoothModulus_zero hε]

theorem actual_smoothModulus_weakEnergy_le {ε : ℝ} (hε : 0 < ε)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) :
    weakEnergy Γ (complexSmoothModulus ε ∘ u) ≤ weakEnergy Γ u := by
  let F := planeLift Γ u
  let W := complexSmoothModulus ε ∘ u
  let g := complexSmoothModulus ε
  have hC := contDiff_complexSmoothModulus hε 1
  have hF : ContDiffOn ℝ 1 F upperPlane := actual_smooth_plane_C1 Γ u hu
  have hEq : planeLift Γ W = g ∘ F := by
    change ActualPDE.zeroExtendedLift Γ W ∘ Complex.equivRealProdCLM.symm = _
    rw [zeroExtendedLift_complexSmoothModulus Γ hε]
    rfl
  have hV (p : Plane) (hp : p ∈ upperPlane) (v : Plane) :
      ‖fderiv ℝ (planeLift Γ W) p v‖ ≤ ‖fderiv ℝ F p v‖ := by
    have hOpen : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
    have hD := ((hF.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by decide)).hasFDerivAt
    have hChain := ((hC.differentiable (by decide) (F p)).hasFDerivAt.comp p hD)
    rw [hEq,hChain.fderiv,ContinuousLinearMap.comp_apply]
    exact norm_fderiv_complexSmoothModulus_apply_le hε _ _
  rw [actual_smooth_weakEnergy_eq_gradient Γ W (actual_smoothModulus_smooth Γ hε u hu),
    actual_smooth_weakEnergy_eq_gradient Γ u hu]
  apply lintegral_mono
  intro z
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg z.im)
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hV (z.re,z.im) z.im_pos (1,0)) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hV (z.re,z.im) z.im_pos (0,1)) 2)

theorem actual_compactSmooth_mem_laplacian_domain
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (u : ActualPDE.Surface Γ → ℂ) (hu : ActualPDE.IsSmoothSquareIntegrable Γ u)
    (hC : HasCompactSupport u) :
    hu.2.toLp u ∈ (ActualOperator.laplacian Γ hG).domain := by
  obtain ⟨_,_,_,hGraph⟩ :=
    WP.V5.Stage1.MarkedQuotientTransport.compact_smooth_in_actual_closed_graph Γ u hu hC
  rw [← ActualOperator.laplacian_graph Γ hG] at hGraph
  obtain ⟨p,hp,_⟩ := (ActualOperator.laplacian Γ hG).mem_graph_iff.mp hGraph
  change (p : ActualOperator.H Γ) = hu.2.toLp u at hp
  rw [← hp]
  exact p.property

end WP.V5.Spectral.PositiveGround

end

/-! The actual ground-state modulus belongs to the original operator's
bottom eigenspace, via original compact smooth representatives. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.PositiveGround

open WP.Analysis

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.DenseSpectral.ActualDualEnergy

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private theorem actual_laplacian_formallySymmetric :
    (ActualOperator.laplacian Γ hG).IsFormalAdjoint (ActualOperator.laplacian Γ hG) := by
  let A := ActualOperator.laplacian Γ hG
  have hA : IsSelfAdjoint A := ActualOperator.laplacian_selfAdjoint Γ hG
  have hFormal := A.adjoint_isFormalAdjoint hA.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hA] at hFormal

private theorem actual_domain_pair_of_compactCore (p : ActualOperator.H Γ × ActualOperator.H Γ)
    (hp : p ∈ ActualOperator.compactCoreGraph Γ) :
    ∃ hd : p.1 ∈ (ActualOperator.laplacian Γ hG).domain,
      ActualOperator.laplacian Γ hG ⟨p.1,hd⟩ = p.2 := by
  have hGraph : p ∈ (ActualOperator.laplacian Γ hG).graph := by
    rw [ActualOperator.laplacian_graph]
    exact (ActualOperator.compactCoreGraph Γ).le_topologicalClosure hp
  obtain ⟨x,hx,hAx⟩ := (ActualOperator.laplacian Γ hG).mem_graph_iff.mp hGraph
  have hd : p.1 ∈ (ActualOperator.laplacian Γ hG).domain := hx ▸ x.property
  have he : x = ⟨p.1,hd⟩ := Subtype.ext hx
  exact ⟨hd, he ▸ hAx⟩

private theorem actual_ground_approx_core (u : ActualOperator.H Γ) (lam : ℝ)
    (hu : u ∈ eigenspace (ActualOperator.laplacian Γ hG) lam) :
    ∃ p : ℕ → ActualOperator.H Γ × ActualOperator.H Γ,
      (∀ n, p n ∈ ActualOperator.compactCoreGraph Γ) ∧
      Tendsto p atTop (𝓝 (u,(lam : ℂ) • u)) := by
  let A := ActualOperator.laplacian Γ hG
  obtain ⟨hd,hA⟩ := (mem_eigenspace_iff A lam u).mp hu
  have hGraph := (ActualOperator.laplacian Γ hG).mem_graph ⟨u,hd⟩
  rw [hA,ActualOperator.laplacian_graph] at hGraph
  change (u,(lam : ℂ) • u) ∈ closure (ActualOperator.compactCoreGraph Γ : Set _) at hGraph
  exact mem_closure_iff_seq_limit.mp hGraph

/-- Modulus on the representative of the actual bottom eigenspace vector
keeps the same actual eigenspace and L² class normalization. -/
theorem actual_modulus_mem_bottom_eigenspace [Nontrivial (ActualOperator.H Γ)]
    (u : ActualOperator.H Γ)
    (hu : u ∈ eigenspace (ActualOperator.laplacian Γ hG)
      (sInf (realSpectrum (ActualOperator.laplacian Γ hG)))) :
    (memLp_modulus (Lp.memLp u)).toLp
      (modulusValue ∘ (u : ActualPDE.Surface Γ → ℂ)) ∈
      eigenspace (ActualOperator.laplacian Γ hG)
        (sInf (realSpectrum (ActualOperator.laplacian Γ hG))) := by
  let A := ActualOperator.laplacian Γ hG
  have hA : IsSelfAdjoint A := ActualOperator.laplacian_selfAdjoint Γ hG
  have hClosed : A.IsClosed := ActualOperator.laplacian_isClosed Γ hG
  have hP := ActualOperator.laplacian_nonnegative Γ hG
  let lam := sInf (realSpectrum A)
  let m := (memLp_modulus (Lp.memLp u)).toLp
    (modulusValue ∘ (u : ActualPDE.Surface Γ → ℂ))
  have hmNorm : ‖m‖ = ‖u‖ := by simpa only [m,Lp.toLp_coeFn] using norm_modulus_toLp (Lp.memLp u)
  obtain ⟨p,hp,hT⟩ := actual_ground_approx_core Γ hG u lam hu
  rw [nhds_prod_eq] at hT
  choose dom hDom using fun n => actual_domain_pair_of_compactCore Γ hG (p n) (hp n)
  let x (n : ℕ) : A.domain := ⟨(p n).1,dom n⟩
  have hCore (n : ℕ) := (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ (p n)).mp (hp n)
  choose F J hF hJ hFc hFJ hFmass hJmass using hCore
  let f (n : ℕ) := (hF n).2.toLp (F n)
  have hFmass' (n : ℕ) : f n = (x n : ActualOperator.H Γ) := hFmass n
  have hBound (n : ℕ) :
      ∃ ε > 0, ∃ hg : ActualPDE.IsSmoothSquareIntegrable Γ (complexSmoothModulus ε ∘ F n),
        dist (hg.2.toLp _) ((memLp_modulus (hF n).2).toLp _) < 1 / ((n : ℝ) + 1) := by
    obtain ⟨ε,hε,hM,hD⟩ := exists_smooth_modulus_toLp_dist_lt (hF n).2 (hFc n) (by positivity :
      0 < 1 / ((n : ℝ) + 1))
    exact ⟨ε,hε,actual_smoothModulus_smooth Γ hε (F n) (hF n),hD⟩
  choose ε hε hg hD using hBound
  let g (n : ℕ) := complexSmoothModulus (ε n) ∘ F n
  let y (n : ℕ) : A.domain :=
    ⟨(hg n).2.toLp (g n),actual_compactSmooth_mem_laplacian_domain Γ hG (g n) (hg n)
      (actual_smoothModulus_hasCompactSupport Γ (hε n) (F n) (hFc n))⟩
  have hfL : Tendsto f atTop (𝓝 u) := by
    simpa only [f,hFmass] using hT.fst
  have hErr : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hAt : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    rw [show (fun n : ℕ => 1 / ((n : ℝ) + 1)) =
        (fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (n : ℝ) + 1) from funext fun _ => one_div _]
    exact tendsto_inv_atTop_zero.comp hAt
  have hmF : Tendsto (fun n => (memLp_modulus (hF n).2).toLp
      (modulusValue ∘ F n)) atTop (𝓝 m) := by
    rw [tendsto_iff_dist_tendsto_zero] at hfL ⊢
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hfL
    simpa only [m,f,Lp.toLp_coeFn] using modulus_toLp_dist_le (hF n).2 (Lp.memLp u)
  have hgL : Tendsto (fun n => (y n : ActualOperator.H Γ)) atTop (𝓝 m) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hmF' := (tendsto_iff_dist_tendsto_zero.mp hmF)
    have hSum : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) +
        dist ((memLp_modulus (hF n).2).toLp (modulusValue ∘ F n)) m) atTop (𝓝 0) := by
      simpa only [zero_add] using hErr.add hmF'
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hSum
    intro n
    exact (dist_triangle (y n : ActualOperator.H Γ)
      ((memLp_modulus (hF n).2).toLp (modulusValue ∘ F n)) m).trans
      (add_le_add (hD n).le le_rfl)
  have hForm := actual_laplacian_formallySymmetric Γ hG
  have hEnergy (v : A.domain) : energy Γ hG (v : ActualOperator.H Γ) =
      ENNReal.ofReal (inner ℂ (v : ActualOperator.H Γ) (A v)).re :=
    WP.V5.Spectral.OriginalRayleigh.actual_energy_eq_domain_inner Γ hG hForm hP v
  have hHigh (n : ℕ) : (inner ℂ (y n : ActualOperator.H Γ) (A (y n))).re ≤
      (inner ℂ (x n : ActualOperator.H Γ) (A (x n))).re := by
    apply (ENNReal.ofReal_le_ofReal_iff (hP (x n))).mp
    rw [← hEnergy, ← hEnergy, ← hFmass']
    change energy Γ hG ((hg n).2.toLp (g n)) ≤ energy Γ hG ((hF n).2.toLp (F n))
    rw [ApprovedClassical.actual_form_dictionary Γ hG,ApprovedClassical.actual_form_dictionary Γ hG]
    exact actual_smoothModulus_weakEnergy_le Γ (hε n) (F n) (hF n)
  have hQx : Tendsto (fun n => (inner ℂ (x n : ActualOperator.H Γ) (A (x n))).re)
      atTop (𝓝 (lam * ‖u‖ ^ 2)) := by
    have hSelf : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
    have hData := Complex.continuous_re.continuousAt.tendsto.comp (hT.fst.inner hT.snd)
    change Tendsto (fun n => (inner ℂ (p n).1 (p n).2).re) atTop
      (𝓝 ((inner ℂ u ((lam : ℂ) • u)).re)) at hData
    rw [inner_smul_right,Complex.re_ofReal_mul,hSelf] at hData
    refine hData.congr' (Eventually.of_forall fun n => ?_)
    change (inner ℂ (p n).1 (p n).2).re = (inner ℂ (p n).1 (A (x n))).re
    have hAction : A (x n) = (p n).2 := hDom n
    rw [hAction]
  have hLow := (hgL.norm.pow 2).const_mul lam
  have hQy : Tendsto (fun n => (inner ℂ (y n : ActualOperator.H Γ) (A (y n))).re)
      atTop (𝓝 (lam * ‖m‖ ^ 2)) := by
    rw [hmNorm] at hLow ⊢
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hQx
      (fun n => actual_spectralBottom_mul_norm_sq_le A hA hClosed hP (y n)) hHigh
  exact mem_eigenspace_of_bottom_form_limit A hA hClosed hP y m hgL hQy

end WP.V5.Spectral.PositiveGround

end

/-! A nonzero bottom eigenvector of the original quotient Laplacian yields
a strictly positive real normalized eigensection of that same operator. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ENNReal Topology Laplacian

namespace WP.V5.Spectral.PositiveGround

open WP.Analysis

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.FunnelSmallSpectrumProof

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

private theorem actual_smooth_section_continuous {u : ActualPDE.Surface Γ → ℂ}
    (hu : ActualPDE.IsSmoothSquareIntegrable Γ u) : Continuous u := by
  apply (OrbitSurface.continuous_iff Γ u).mpr
  have hc := hu.1.continuousOn.comp_continuous
    (f := fun z : ℍ => (z : ℂ)) UpperHalfPlane.continuous_coe (fun z => z.im_pos)
  convert hc using 1
  funext z
  simp [ActualPDE.zeroExtendedLift,z.im_pos]

/-- A nonzero real nonnegative eigensection of the actual quotient
is strictly positive everywhere. -/
theorem actual_nonnegative_eigensection_strictly_positive {u : ActualPDE.Surface Γ → ℂ}
    {lam : ℝ} (hlam : 0 ≤ lam) (hu : ActualPDE.IsEigenSection Γ lam u)
    (hRe : ∀ p, (u p).im = 0 ∧ 0 ≤ (u p).re) (hn : hu.1.2.toLp u ≠ 0) :
    ∀ p, 0 < (u p).re := by
  let U := ActualPDE.upperHalfPlaneSet
  let F := Complex.re ∘ ActualPDE.zeroExtendedLift Γ u
  have hU : IsOpen U := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hUConvex : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < x.im at hx
    change 0 < y.im at hy
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im,Complex.smul_im]
    let m := min x.im y.im
    have hm : 0 < m := lt_min hx hy
    calc
      0 < m := hm
      _ = a * m + b * m := by rw [← add_mul,hab,one_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
  have hSmooth : ContDiffOn ℝ 2 F U := Complex.reCLM.contDiff.comp_contDiffOn
    (hu.1.1.of_le (by decide))
  have hFun (z : ℍ) : F (z : ℂ) = (u (OrbitSurface.projection Γ z)).re := by
    simp [F,Function.comp_apply,ActualPDE.zeroExtendedLift,z.im_pos]
  have hNonneg (z : ℂ) (hz : z ∈ U) : 0 ≤ F z := by
    let z' : ℍ := ⟨z,hz⟩
    change 0 ≤ F (z' : ℂ)
    rw [hFun]
    exact (hRe _).2
  have hLaplacian (z : ℂ) (hz : z ∈ U) : Δ F z ≤ 0 := by
    let w : ℍ := ⟨z,hz⟩
    have hR := congrArg Complex.re (hu.2 w)
    change (-((w.im ^ 2 : ℝ) : ℂ) * Δ (ActualPDE.zeroExtendedLift Γ u) (w : ℂ)).re =
      ((lam : ℂ) * u (OrbitSurface.projection Γ w)).re at hR
    rw [← Complex.ofReal_neg, Complex.re_ofReal_mul, Complex.re_ofReal_mul] at hR
    have hC : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) z :=
      (hu.1.1.of_le (by simp)).contDiffAt (hU.mem_nhds hz)
    change Δ (Complex.reCLM ∘ ActualPDE.zeroExtendedLift Γ u) z ≤ 0
    rw [hC.laplacian_CLM_comp_left]
    have hPos : 0 < w.im ^ 2 := sq_pos_of_pos w.im_pos
    have hb : 0 ≤ lam * (u (OrbitSurface.projection Γ w)).re :=
      mul_nonneg hlam (hRe _).2
    have hh : 0 ≤ -(Δ (ActualPDE.zeroExtendedLift Γ u) z).re * w.im ^ 2 := calc
      0 ≤ lam * (u (OrbitSurface.projection Γ w)).re := hb
      _ = (-w.im ^ 2) * (Δ (ActualPDE.zeroExtendedLift Γ u) z).re := hR.symm
      _ = _ := by ring
    exact neg_nonneg.mp (nonneg_of_mul_nonneg_left hh hPos)
  have hSome : ∃ p, 0 < (u p).re := by
    by_contra! h
    have hz (p : ActualPDE.Surface Γ) : u p = 0 :=
      Complex.ext (by simpa only [Complex.zero_re] using le_antisymm (h p) (hRe p).2)
        (by simpa only [Complex.zero_im] using (hRe p).1)
    have hZero : u = 0 := funext hz
    have hLp : hu.1.2.toLp u = 0 := by
      subst u
      exact hu.1.2.toLp_zero
    exact hn hLp
  obtain ⟨p₀,hp₀⟩ := hSome
  obtain ⟨z₀,rfl⟩ := OrbitSurface.projection_surjective Γ p₀
  have hF₀ : 0 < F (z₀ : ℂ) := by rw [hFun]; exact hp₀
  intro p
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ p
  rw [← hFun z]
  exact planar_strictly_positive_of_nonzero U hU hUConvex.isPreconnected hSmooth
    hNonneg hLaplacian z₀.im_pos hF₀ z z.im_pos

/-- The literal source target, recovered from the original normalized
Hilbert vector and the true local PDE on its original quotient. -/
theorem actual_positive_ground_of_bottom_eigenvalue :
    let lam := sInf (realSpectrum (ActualOperator.laplacian Γ hG))
    IsEigenvalue (ActualOperator.laplacian Γ hG) lam →
    ∃ u : ActualPDE.Surface Γ → ℂ, ∃ hu : ActualPDE.IsEigenSection Γ lam u,
      (∀ p, (u p).im = 0 ∧ 0 < (u p).re) ∧ ‖hu.1.2.toLp u‖ = 1 ∧
        hu.1.2.toLp u ∈ eigenspace (ActualOperator.laplacian Γ hG) lam := by
  let A := ActualOperator.laplacian Γ hG
  intro lam hEig
  obtain ⟨b,hb,hb₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hEig
  have : Nontrivial (ActualOperator.H Γ) := ⟨⟨b,0,hb₀⟩⟩
  let f : ActualOperator.H Γ := ((‖b‖⁻¹ : ℝ) : ℂ) • b
  have hf : f ∈ eigenspace A lam := (eigenspace A lam).smul_mem _ hb
  have hfNorm : ‖f‖ = 1 := by
    change ‖((‖b‖⁻¹ : ℝ) : ℂ) • b‖ = 1
    rw [norm_smul,Complex.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg b))]
    exact inv_mul_cancel₀ (norm_pos_iff.mpr hb₀).ne'
  let hMF := memLp_modulus (Lp.memLp f)
  let w := hMF.toLp (modulusValue ∘ (f : ActualPDE.Surface Γ → ℂ))
  have hw : w ∈ eigenspace A lam := actual_modulus_mem_bottom_eigenspace Γ hG f hf
  have hwNorm : ‖w‖ = 1 := by
    have hNorm := norm_modulus_toLp (Lp.memLp f)
    change ‖w‖ = ‖(Lp.memLp f).toLp (f : ActualPDE.Surface Γ → ℂ)‖ at hNorm
    rwa [Lp.toLp_coeFn,hfNorm] at hNorm
  have hw' : w ∈ ActualPDE.eigenL2Vectors Γ lam := by
    rw [← ActualOperator.eigenspace_carrier_eq_pde Γ hG]
    exact hw
  obtain ⟨u,hu,huW⟩ := hw'
  have hA₁ := MemLp.coeFn_toLp hu.1.2
  rw [huW] at hA₁
  have hA₂ : w =ᵐ[ActualPDE.surfaceArea Γ] modulusValue ∘
      (f : ActualPDE.Surface Γ → ℂ) := hMF.coeFn_toLp
  have hAbs : u = modulusValue ∘ u := by
    apply Measure.eq_of_ae_eq (μ := ActualPDE.surfaceArea Γ) _
      (actual_smooth_section_continuous Γ hu.1)
      (continuous_modulusValue.comp (actual_smooth_section_continuous Γ hu.1))
    filter_upwards [hA₁.symm.trans hA₂] with p hp
    rw [Function.comp_apply] at hp ⊢
    rw [hp]
    simp only [modulusValue,Complex.norm_of_nonneg (norm_nonneg (f p))]
  have hRe (p : ActualPDE.Surface Γ) : (u p).im = 0 ∧ 0 ≤ (u p).re := by
    have h := congrFun hAbs p
    change u p = (‖u p‖ : ℂ) at h
    refine ⟨(congrArg Complex.im h).trans (Complex.ofReal_im _), ?_⟩
    rw [congrArg Complex.re h, Complex.ofReal_re]
    exact norm_nonneg _
  have hL : 0 ≤ lam := by
    have hPos := ActualOperator.laplacian_nonnegative Γ hG
    obtain ⟨hd,hAf⟩ := (mem_eigenspace_iff A lam f).mp hf
    have hq := hPos ⟨f,hd⟩
    change 0 ≤ (inner ℂ f (A ⟨f,hd⟩)).re at hq
    have hReSelf : (inner ℂ f f).re = ‖f‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) f
    rw [hAf,inner_smul_right,Complex.re_ofReal_mul,hReSelf,
      hfNorm,one_pow,mul_one] at hq
    exact hq
  have hn : ‖hu.1.2.toLp u‖ = 1 := huW ▸ hwNorm
  have hNonzero : hu.1.2.toLp u ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact zero_ne_one hn
  refine ⟨u,hu,fun p => ⟨(hRe p).1,
    actual_nonnegative_eigensection_strictly_positive Γ hL hu hRe hNonzero p⟩,hn,?_⟩
  rwa [huW]

end WP.V5.Spectral.PositiveGround

end

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.PositiveActualGroundClassical
open Set MeasureTheory WP.V5.Task2.CriticalMoving
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups

/-- Sullivan, Theorem 2.8, for the original complete-quotient Laplacian. -/
theorem positive_actual_bottom_eigenstate :
  ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)),
    ¬IsCompact (univ : Set (ActualPDE.Surface Γ)) →
    let lam := sInf (realSpectrum (ActualOperator.laplacian Γ hG))
    IsEigenvalue (ActualOperator.laplacian Γ hG) lam →
    ∃ u : ActualPDE.Surface Γ → ℂ,
      ∃ hu : ActualPDE.IsEigenSection Γ lam u,
        (∀ p, (u p).im=0 ∧ 0<(u p).re) ∧
        ‖hu.1.2.toLp u‖=1 ∧
        hu.1.2.toLp u ∈ eigenspace (ActualOperator.laplacian Γ hG) lam := by
  intro Γ _ _ hG _
  exact WP.V5.Spectral.PositiveGround.actual_positive_ground_of_bottom_eigenvalue Γ hG

end WP.V5.Spectral.PositiveActualGroundClassical
