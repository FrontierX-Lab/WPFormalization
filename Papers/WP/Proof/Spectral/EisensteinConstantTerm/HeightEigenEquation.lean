import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Papers.WP.Proof.Spectral.Funnel.Energy.FermiLaplacian
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The actual initial Eisenstein summands satisfy the original positive
hyperbolic Laplace equation with the complex parameter s(1-s). -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Filter Topology InnerProductSpace
open scoped UpperHalfPlane MatrixGroups ContDiff

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Spectral.FunnelModes
open WP.V5.Stage1.FermiCollar (moebiusComplex)

private def realHeightPower (s : ℂ) (x : ℝ) : ℂ := (x : ℂ)^s

private theorem realHeightPower_contDiffAt (s : ℂ) {x : ℝ} (hx : 0 < x) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (realHeightPower s) x := by
  let f := fun y : ℝ => ((Real.log y : ℝ) : ℂ)*s
  have hlog := (Real.contDiffAt_log (n := n)).mpr hx.ne'
  have hf : ContDiffAt ℝ n f x := (Complex.ofRealCLM.contDiff.contDiffAt.comp x hlog).mul contDiffAt_const
  refine (Complex.contDiff_exp.contDiffAt.comp x hf).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  have hY : 0 < y := hy
  unfold realHeightPower
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
    ←Complex.ofReal_log hY.le]
  rfl

private theorem realHeightPower_second (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (realHeightPower s) x = s*(s-1)*(x : ℂ)^(s-2) := by
  have hD : deriv (realHeightPower s) =ᶠ[𝓝 x] (fun y : ℝ => s * (y : ℂ)^(s-1)) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    have hY : 0 < y := hy
    exact (hasDerivAt_ofReal_cpow_const hY.ne' hs0).deriv
  rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hD.deriv_eq]
  have hD2 := (hasDerivAt_ofReal_cpow_const hx.ne' (sub_ne_zero.mpr hs1)).const_mul s
  rw [hD2.deriv]
  rw [show s-1-1 = s-2 by ring]
  ring

/-- The original physical height profile is smooth inside the actual chart. -/
def upstairsHeightPower (s : ℂ) (z : ℂ) : ℂ := (z.im : ℂ)^s

theorem upstairsHeightPower_contDiffAt (s : ℂ) (z : ℂ) (hz : 0 < z.im) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (upstairsHeightPower s) z :=
  (realHeightPower_contDiffAt s hz n).comp z Complex.imCLM.contDiff.contDiffAt

/-- The exact two-dimensional Euclidean Laplacian of the height wave. -/
theorem upstairsHeightPower_euclidean_laplacian_regular (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1)
    (z : ℂ) (hz : 0 < z.im) :
    Laplacian.laplacian (upstairsHeightPower s) z = s*(s-1)*(z.im : ℂ)^(s-2) := by
  let p := realHeightPower s
  let L := Complex.imCLM
  let U := Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_Ioi
  have hPre : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hZ : L z ∈ U := hz
  have hp : ContDiffOn ℝ 2 p U := fun x hx => (realHeightPower_contDiffAt s hx 2).contDiffWithinAt
  have h := L.iteratedFDerivWithin_comp_right hp hU.uniqueDiffOn hPre.uniqueDiffOn hZ
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hPre hZ,iteratedFDerivWithin_of_isOpen 2 hU hZ] at h
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  change iteratedFDeriv ℝ 2 (p ∘ L) z ![1,1] +
    iteratedFDeriv ℝ 2 (p ∘ L) z ![Complex.I,Complex.I] = _
  rw [h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hz₀ : (fun i : Fin 2 => L (![1,1] i)) = 0 := by
    funext i
    fin_cases i <;> simp [L]
  have hz₁ : (fun i : Fin 2 => L (![Complex.I,Complex.I] i)) = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [L]
  have hZero : iteratedFDeriv ℝ 2 p (L z) 0 = 0 :=
    (iteratedFDeriv ℝ 2 p (L z)).map_coord_zero (0 : Fin 2) rfl
  rw [hz₀,hz₁,hZero,zero_add,←iteratedDeriv_eq_iteratedFDeriv]
  exact realHeightPower_second s hs0 hs1 hz

theorem upstairsHeightPower_euclidean_laplacian (s : ℂ) (hs : 1 < s.re)
    (z : ℂ) (hz : 0 < z.im) :
    Laplacian.laplacian (upstairsHeightPower s) z = s*(s-1)*(z.im : ℂ)^(s-2) :=
  upstairsHeightPower_euclidean_laplacian_regular s (by rintro rfl; norm_num at hs)
    (by rintro rfl; norm_num at hs) z hz

theorem upstairsHeightPower_positive_expression (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (z : ℍ) :
    -z.im^2 • Laplacian.laplacian (upstairsHeightPower s) (z : ℂ) =
      s*(1-s)*upstairsHeightPower s (z : ℂ) := by
  rw [upstairsHeightPower_euclidean_laplacian_regular s hs0 hs1 _ z.im_pos,Complex.real_smul,Complex.ofReal_neg,
    Complex.ofReal_pow,UpperHalfPlane.coe_im]
  have hp : (z.im : ℂ)^2 * (z.im : ℂ)^(s-2) = (z.im : ℂ)^s := by
    rw [show (z.im : ℂ)^2 = (z.im : ℂ)^((2 : ℕ) : ℂ) from (Complex.cpow_natCast _ _).symm,
      ←Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr z.im_ne_zero)]
    congr 1
    push_cast
    ring
  calc
    _ = s*(1-s)*((z.im : ℂ)^2*(z.im : ℂ)^(s-2)) := by ring
    _ = _ := by rw [hp]; rfl

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

/-- The actual upstairs smooth representative of a single original
Eisenstein summand. -/
def upstairsInitialEisensteinSummand (j : Fin C.count) (s : ℂ) (q : CuspCosets Γ C j) : ℂ → ℂ :=
  upstairsHeightPower s ∘ moebiusComplex
    (Matrix.SpecialLinearGroup.mapGL ℝ ((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The literal summands have the original physical hyperbolic eigenvalue
and the exact source term on the actual upper half-plane. -/
theorem upstairs_initial_eisenstein_summand_equation_regular
    (j : Fin C.count) (s : ℂ) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (q : CuspCosets Γ C j) (z : ℍ) :
    -z.im^2 • Laplacian.laplacian (upstairsInitialEisensteinSummand Γ C j s q) (z : ℂ) =
      s*(1-s)*initialEisensteinTerm Γ C j s z q := by
  let A := (C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  have hdet : 0 < g.val.det := by simp [g]
  have hf := upstairsHeightPower_contDiffAt s ((g • z : ℍ) : ℂ) (g • z).im_pos 2
  have h := hyperbolic_laplacian_moebius g hdet (upstairsHeightPower s) z hf
  change -z.im^2 • Laplacian.laplacian (upstairsHeightPower s ∘ moebiusComplex g) (z : ℂ) = _
  rw [neg_smul,h,←neg_smul,upstairsHeightPower_positive_expression s hs0 hs1 (g • z)]
  change s*(1-s)*((A • z).im : ℂ)^s = _
  simp only [A,mul_smul,initialEisensteinTerm]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem upstairs_initial_eisenstein_summand_equation
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (q : CuspCosets Γ C j) (z : ℍ) :
    -z.im^2 • Laplacian.laplacian (upstairsInitialEisensteinSummand Γ C j s q) (z : ℂ) =
      s*(1-s)*initialEisensteinTerm Γ C j s z q :=
  upstairs_initial_eisenstein_summand_equation_regular Γ C j s
    (by rintro rfl; norm_num at hs) (by rintro rfl; norm_num at hs) q z

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The actual left-coset summand is smooth on the original chart. -/
theorem upstairs_initial_eisenstein_summand_smooth
    (j : Fin C.count) (s : ℂ) (q : CuspCosets Γ C j) :
    ContDiffOn ℝ (⊤ : ℕ∞) (upstairsInitialEisensteinSummand Γ C j s q)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  let w : ℍ := ⟨z,hz⟩
  let A := Matrix.SpecialLinearGroup.mapGL ℝ ((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ)))
  have hA : 0 < A.val.det := by simp [A]
  have hMo : AnalyticAt ℂ (moebiusComplex A) z := UpperHalfPlane.analyticAt_smul hA w
  have hPos : 0 < (moebiusComplex A z).im := (A • UpperHalfPlane.ofComplex z).im_pos
  exact ((upstairsHeightPower_contDiffAt s (moebiusComplex A z) hPos (⊤ : ℕ∞)).comp z
    (hMo.contDiffAt.restrict_scalars ℝ)).contDiffWithinAt

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The smooth upstairs summand at a physical point is exactly the original
term of the peripheral series. -/
theorem upstairs_initial_eisenstein_summand_apply
    (j : Fin C.count) (s : ℂ) (q : CuspCosets Γ C j) (z : ℍ) :
    upstairsInitialEisensteinSummand Γ C j s q (z : ℂ) = initialEisensteinTerm Γ C j s z q := by
  change ((((C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))) • UpperHalfPlane.ofComplex (z:ℂ)).im : ℂ)^s = _
  rw [UpperHalfPlane.ofComplex_apply,mul_smul]
  rfl

#print axioms upstairsHeightPower_euclidean_laplacian
#print axioms upstairs_initial_eisenstein_summand_equation

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
