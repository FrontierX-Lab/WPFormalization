import Papers.WP.Proof.Spectral.EisensteinConstantTerm.InitialResolvent
import Papers.WP.Proof.Spectral.ActualLaplacian.ActualAdjointEigenRepresentative

/-! At every nonreal spectral parameter, the compact cusp forcing produces
a uniquely normalized smooth wave on the original quotient. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal ActualOperator PartialSpectral

local notation "U" => UpperHalfPlane.upperHalfPlaneSet

private theorem smooth_local_euclidean_laplacian {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (Laplacian.laplacian f) U := by
  have hOpen := UpperHalfPlane.isOpen_upperHalfPlaneSet
  let D (a : ℂ) (g : ℂ → ℂ) (z : ℂ) := fderiv ℝ g z a
  have hD (a : ℂ) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) : ContDiffOn ℝ ∞ (D a g) U :=
    (hg.fderiv_of_isOpen hOpen (by simp)).clm_apply contDiffOn_const
  apply ((hD 1 (hD 1 hf)).add (hD Complex.I (hD Complex.I hf))).congr
  intro z hz
  have hf₂ : ContDiffAt ℝ 2 f z := ((hf z hz).contDiffAt (hOpen.mem_nhds hz)).of_le (by simp)
  have he (a : ℂ) : D a (D a f) z = iteratedFDeriv ℝ 2 f z ![a,a] := by
    let L : (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ a
    have h := L.hasFDerivAt.comp z ((hf₂.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt
    change fderiv ℝ (L ∘ fderiv ℝ f) z a = _
    rw [h.fderiv,ContinuousLinearMap.comp_apply,iteratedFDeriv_two_apply]
    rfl
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change (iteratedFDeriv ℝ 2 f z) ![1,1] + (iteratedFDeriv ℝ 2 f z) ![Complex.I,Complex.I] = _
  rw [←he,←he]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (C : Cusps.CuspAtlas Γ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem zeroExtendedLift_add_or_sub (f g : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (f+g) = ActualPDE.zeroExtendedLift Γ f + ActualPDE.zeroExtendedLift Γ g ∧
    ActualPDE.zeroExtendedLift Γ (f-g) = ActualPDE.zeroExtendedLift Γ f - ActualPDE.zeroExtendedLift Γ g := by
  constructor <;> funext z <;> by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem zeroExtendedLift_neg (f : ActualPDE.Surface Γ → ℂ) :
    ActualPDE.zeroExtendedLift Γ (-f) = -(ActualPDE.zeroExtendedLift Γ f) := by
  funext z
  by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift,hz]

private theorem parametric_eigenvalue_im_ne_zero (s : ℂ) (hs : 1/2 < s.re) (hsI : s.im ≠ 0) :
    (s*(1-s)).im ≠ 0 := by
  have h : (s*(1-s)).im = (1-2*s.re)*s.im := by
    simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub]
    ring
  rw [h]
  exact mul_ne_zero (by linarith) hsI

/-- The original incoming cutoff and the genuine nonreal resolvent yield a
smooth solution on the same quotient, with its exact incoming normalization. -/
theorem exists_actual_nonreal_resolvent_eisenstein_wave
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (j : Fin C.count) (s : ℂ) (hs : 1/2 < s.re) (hsI : s.im ≠ 0)
    {T : ℝ} (hT : C.height j < T) :
    ∃ u : ActualPDE.Surface Γ → ℂ, ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) U ∧
      (∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z)) ∧
      MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ) := by
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  let b := originalIncomingCuspWave Γ C j s T
  have hB := original_incoming_cusp_wave_smooth Γ C j s hT
  have hs0 : s ≠ 0 := fun h => hsI (by simp [h])
  have hs1 : s ≠ 1 := fun h => hsI (by simp [h])
  obtain ⟨F,hFC,hF,_,hPDE⟩ := exists_original_incoming_cusp_compact_force_regular Γ C j s hs0 hs1 hT
  let zF := ActualPDE.zeroExtendedLift Γ F
  let zB := ActualPDE.zeroExtendedLift Γ b
  have hFLift : ContDiffOn ℝ ∞ zF U := by
    have hY : ContDiff ℝ ∞ (fun w : ℂ => ((w.im^2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.pow 2)
    apply (hY.contDiffOn.neg.mul (smooth_local_euclidean_laplacian hB) |>.sub
      (contDiffOn_const.mul hB)).congr
    intro z hz
    let w : ℍ := ⟨z,hz⟩
    have h := hPDE w
    have hLiftB : zB z = b (OrbitSurface.projection Γ w) := by
      simp only [zB,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < z.im from hz),w]
    have hLiftF : zF z = F (OrbitSurface.projection Γ w) := by
      simp only [zF,ActualPDE.zeroExtendedLift,dite_eq_left (show 0 < z.im from hz),w]
    rw [hLiftF]
    change F (OrbitSurface.projection Γ w) =
      -(((z.im^2 : ℝ) : ℂ))*Laplacian.laplacian zB z - eigenvalue*zB z
    rw [hLiftB]
    exact h.symm
  have hSource : ActualPDE.IsSmoothSquareIntegrable Γ (-F) := by
    refine ⟨?_,hF.neg⟩
    rw [zeroExtendedLift_neg Γ F]
    exact hFLift.neg
  obtain ⟨R,hRight,_⟩ := actual_laplacian_has_nonreal_resolvent Γ hG eigenvalue
    (parametric_eigenvalue_im_ne_zero s hs hsI)
  let source := hSource.2.toLp (-F)
  obtain ⟨hx,hEq⟩ := hRight source
  let x : A.domain := ⟨R source,hx⟩
  have hxEq : A x = eigenvalue • (x : ActualOperator.H Γ) + source := (sub_eq_iff_eq_add.mp hEq).trans (add_comm _ _)
  have hAdj : ((x : ActualOperator.H Γ),eigenvalue • (x : ActualOperator.H Γ) + source) ∈ (compactCoreGraph Γ).adjoint := by
    let h0 := compactCoreGraph_singleValued Γ
    let T₀ := minimalLaplacian Γ h0
    have hTA : A = T₀.adjoint := laplacian_eq_maximal Γ h0 hG
    have hTg : T₀.graph = compactCoreGraph Γ := operatorFromGraph_graph _ h0
    have hTd : Dense (T₀.domain : Set (ActualOperator.H Γ)) := compactCoreGraph_dense Γ
    rw [←hTg,←LinearPMap.adjoint_graph_eq_graph_adjoint hTd,←hTA,←hxEq]
    exact A.mem_graph x
  obtain ⟨v,hV,hVE,_⟩ := actual_adjoint_forced_vector_has_smooth_section_complex Γ
    (x : ActualOperator.H Γ) eigenvalue (-F) hSource hFC.neg.measurable hAdj
  have hLift := (zeroExtendedLift_add_or_sub Γ b v).1
  refine ⟨b+v,?_,?_,?_⟩
  · rw [hLift]
    exact hB.add hV.1
  · intro z
    have hW : (z : ℂ) ∈ U := z.im_pos
    have hN := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hW
    have hB2 : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ b) (z : ℂ) :=
      ((hB z hW).contDiffAt hN).of_le (by simp)
    have hV2 : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ v) (z : ℂ) :=
      ((hV.1 z hW).contDiffAt hN).of_le (by simp)
    have hL : ActualPDE.positiveHyperbolicExpression Γ (b+v) z =
        ActualPDE.positiveHyperbolicExpression Γ b z + ActualPDE.positiveHyperbolicExpression Γ v z := by
      simp only [ActualPDE.positiveHyperbolicExpression,hLift,hB2.laplacian_add hV2,mul_add]
    rw [hL,hVE z]
    have hFz := hPDE z
    change ActualPDE.positiveHyperbolicExpression Γ b z - eigenvalue*b (OrbitSurface.projection Γ z) =
      F (OrbitSurface.projection Γ z) at hFz
    change ActualPDE.positiveHyperbolicExpression Γ b z +
      (eigenvalue*v (OrbitSurface.projection Γ z) + -F (OrbitSurface.projection Γ z)) =
      eigenvalue*(b (OrbitSurface.projection Γ z) + v (OrbitSurface.projection Γ z))
    rw [←hFz]
    ring
  · change MemLp (b+v-b) 2 (ActualPDE.surfaceArea Γ)
    rw [add_sub_cancel_left]
    exact hV.2

/-- The literal incoming normalization determines the actual smooth wave
uniquely at every nonreal spectral parameter. -/
theorem actual_nonreal_resolvent_eisenstein_wave_unique
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (j : Fin C.count) (s : ℂ) (hs : 1/2 < s.re) (hsI : s.im ≠ 0) (T : ℝ)
    (u v : ActualPDE.Surface Γ → ℂ)
    (hu : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) U)
    (hv : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ v) U)
    (huE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (hvE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ v z = s*(1-s)*v (OrbitSurface.projection Γ z))
    (huL : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ))
    (hvL : MemLp (v-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ)) : u = v := by
  let A := laplacian Γ hG
  let eigenvalue := s*(1-s)
  let b := originalIncomingCuspWave Γ C j s T
  let w := u-v
  have hRearr : w = (u-b)-(v-b) := by
    funext p
    change u p-v p = (u p-b p)-(v p-b p)
    ring
  have hw : ActualPDE.IsSmoothSquareIntegrable Γ w := by
    refine ⟨?_,?_⟩
    · rw [(zeroExtendedLift_add_or_sub Γ u v).2]
      exact hu.sub hv
    · rw [hRearr]
      exact huL.sub hvL
  have hLambda : MemLp (eigenvalue • w) 2 (ActualPDE.surfaceArea Γ) := hw.2.const_smul _
  have hwE (z : ℍ) : ActualPDE.positiveHyperbolicExpression Γ w z =
      (eigenvalue • w) (OrbitSurface.projection Γ z) := by
    have hN := UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show (z : ℂ) ∈ U from z.im_pos)
    have hu₂ : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ u) (z : ℂ) :=
      ((hu z z.im_pos).contDiffAt hN).of_le (by simp)
    have hv₂ : ContDiffAt ℝ 2 (ActualPDE.zeroExtendedLift Γ v) (z : ℂ) :=
      ((hv z z.im_pos).contDiffAt hN).of_le (by simp)
    have hS : ActualPDE.positiveHyperbolicExpression Γ w z =
        ActualPDE.positiveHyperbolicExpression Γ u z - ActualPDE.positiveHyperbolicExpression Γ v z := by
      change ActualPDE.positiveHyperbolicExpression Γ (u-v) z = _
      simp only [ActualPDE.positiveHyperbolicExpression,(zeroExtendedLift_add_or_sub Γ u v).2,
        hu₂.laplacian_sub hv₂,mul_sub]
    rw [hS,huE,hvE]
    change _ = (s*(1-s))*(u (OrbitSurface.projection Γ z)-v (OrbitSurface.projection Γ z))
    ring
  obtain ⟨R,_,hLeft⟩ := actual_laplacian_has_nonreal_resolvent Γ hG eigenvalue
    (parametric_eigenvalue_im_ne_zero s hs hsI)
  have hGraph := actual_smooth_pair_mem_closed_laplacian_graph Γ hG w (eigenvalue • w) hw hLambda hwE
  rw [MemLp.toLp_const_smul] at hGraph
  obtain ⟨x,hX,hEq⟩ := A.mem_graph_iff.mp hGraph
  have hRes := hLeft x
  change R (A x-eigenvalue • (x : ActualOperator.H Γ)) = (x : ActualOperator.H Γ) at hRes
  change (x : ActualOperator.H Γ) = hw.2.toLp w at hX
  change A x = eigenvalue • hw.2.toLp w at hEq
  rw [hEq,hX,sub_self,map_zero] at hRes
  have hae : w =ᵐ[ActualPDE.surfaceArea Γ] (0 : ActualPDE.Surface Γ → ℂ) := by
    have h := hw.2.coeFn_toLp
    rw [←hRes] at h
    filter_upwards [h,Lp.coeFn_zero ℂ 2 (ActualPDE.surfaceArea Γ)] with p hp hz
    exact hp.symm.trans hz
  have hW : w = 0 := Measure.eq_of_ae_eq hae
    (continuous_of_zeroExtendedLift_continuousOn Γ hw.1.continuousOn) continuous_const
  exact sub_eq_zero.mp hW

/-- The unique resolvent wave agrees with the original prescribed series on
its common initial half-plane, for the exact same source and native atlas. -/
theorem actual_nonreal_resolvent_wave_eq_original_initial
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : ActualPDE.surfaceArea Γ univ ≠ ⊤)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (hsI : s.im ≠ 0) {T : ℝ} (hT : C.height j < T)
    (u : ActualPDE.Surface Γ → ℂ) (hu : ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ u) U)
    (huE : ∀ z : ℍ, ActualPDE.positiveHyperbolicExpression Γ u z = s*(1-s)*u (OrbitSurface.projection Γ z))
    (huL : MemLp (u-originalIncomingCuspWave Γ C j s T) 2 (ActualPDE.surfaceArea Γ)) : u = E j s := by
  have hIni := original_initial_eisenstein_smooth_eigenfunction Γ C E hE j s hs
  have hL := initial_eisenstein_minus_incoming_memLp Γ C E hE hArea j s hs hT
  exact actual_nonreal_resolvent_eisenstein_wave_unique Γ C hG j s (by linarith) hsI T u (E j s)
    hu hIni.1 huE hIni.2 huL hL

#print axioms exists_actual_nonreal_resolvent_eisenstein_wave
#print axioms actual_nonreal_resolvent_eisenstein_wave_unique
#print axioms actual_nonreal_resolvent_wave_eq_original_initial

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
