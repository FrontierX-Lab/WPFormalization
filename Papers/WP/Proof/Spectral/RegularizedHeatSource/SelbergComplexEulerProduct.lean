import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergLocalAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The original complex Selberg Euler product on its half-plane of
convergence, over the same oriented quotient catalogue as the determinant. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set Filter MeasureTheory Real WP.Geometry.HyperbolicModel
open WP.Geometry.ActualOrientedPrimitive WP.V5.Stage1.OrbitalGaussian
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

variable (Γ : Subgroup SL(2,ℝ)) [hDisc : DiscreteTopology Γ] [hFree : IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ≠⊤)

private def selbergEulerExp (p : Primitive Γ × ℕ) (s : ℂ) : ℂ :=
  Complex.exp (-(s+(p.2:ℂ))*(length Γ p.1:ℂ))

/-- The printed complex Euler product before continuation, with both
primitive orientations retained. -/
def actualOrientedSelbergEuler (s : ℂ) : ℂ :=
  ∏' p : Primitive Γ × ℕ, (1-selbergEulerExp Γ p s)

omit hDisc hFree in
private theorem selberg_exp_norm (p : Primitive Γ × ℕ) (s : ℂ) :
    ‖selbergEulerExp Γ p s‖=exp (-(s.re+(p.2:ℝ))*length Γ p.1) := by
  simp [selbergEulerExp,Complex.norm_exp,Complex.mul_re,sub_eq_add_neg]

omit hDisc hFree in
omit hDisc hFree in
private theorem selberg_exp_norm_lt_one (p : Primitive Γ × ℕ) {s : ℂ} (hs : 1<s.re) :
    ‖selbergEulerExp Γ p s‖<1 := by
  rw [selberg_exp_norm]
  apply Real.exp_lt_one_iff.mpr
  exact mul_neg_of_neg_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) p.2]) (length_pos Γ p.1)

omit hDisc hFree in
private theorem selberg_factor_re_pos (p : Primitive Γ × ℕ) {s : ℂ} (hs : 1<s.re) :
    0<(1-selbergEulerExp Γ p s).re := by
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm _).trans_lt (selberg_exp_norm_lt_one Γ p hs))

include hf in
private theorem selberg_log_summable_bound (a : ℝ) (ha : 1<a) :
    ∃ U : Primitive Γ × ℕ → ℝ, Summable U ∧
      ∀ (p : Primitive Γ × ℕ) (s : ℂ), a<s.re →
        ‖Complex.log (1-selbergEulerExp Γ p s)‖≤U p := by
  obtain ⟨d,hd,hD⟩ := actual_unoriented_primitive_period_lower Γ hf
  let ρ := exp (-a*d)
  let C := 1+(1-ρ)⁻¹/2
  let f (p : Primitive Γ) := exp (-a*length Γ p)
  let g (j : ℕ) := (exp (-d))^j
  have hρ : ρ<1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith) hd)
  have hC : 0≤C := by unfold C; positivity [sub_pos.mpr hρ]
  have hg : Summable g := by
    apply summable_geometric_of_norm_lt_one
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hab : Summable (fun p : Primitive Γ × ℕ => f p.1*g p.2) := by
    apply (summable_prod_of_nonneg (fun p : Primitive Γ × ℕ => by
      dsimp [f,g]; positivity)).mpr
    refine ⟨fun p=>hg.mul_left (f p),?_⟩
    simpa only [tsum_mul_left] using (actual_oriented_period_exponential_summable Γ hf a ha).mul_right (∑' j,g j)
  refine ⟨fun p=>C*(f p.1*g p.2),hab.mul_left C,?_⟩
  intro p s hs
  let x := ‖selbergEulerExp Γ p s‖
  let L := length Γ p.1
  have hL : d≤L := hD (forget Γ p.1)
  have hb : x≤f p.1*g p.2 := by
    unfold x f g
    rw [selberg_exp_norm,←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_right hs.le (length_pos Γ p.1).le
    have h₂ := mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) p.2)
    linarith
  have hx : x≤ρ := by
    unfold x ρ
    rw [selberg_exp_norm]
    apply Real.exp_le_exp.mpr
    have ha' : a ≤ s.re+(p.2:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) p.2]
    have h₁ := mul_le_mul_of_nonneg_right ha' (length_pos Γ p.1).le
    have h₂ := mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤a by linarith)
    linarith
  have hx0 : 0≤x := norm_nonneg _
  have hx1 := hx.trans_lt hρ
  have hInv : (1-x)⁻¹≤(1-ρ)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hρ) (sub_le_sub_left hx _)
  have hSq : x^2≤x := by nlinarith
  have hMajor : x^2*(1-x)⁻¹/2≤x*(1-ρ)⁻¹/2 :=
    div_le_div_of_nonneg_right (mul_le_mul hSq hInv (by positivity [sub_pos.mpr hx1]) hx0) (by norm_num)
  calc
    ‖Complex.log (1-selbergEulerExp Γ p s)‖ ≤ x^2*(1-x)⁻¹/2+x := by
      simpa only [sub_eq_add_neg,norm_neg,x] using
        (Complex.norm_log_one_add_le (z:=-(selbergEulerExp Γ p s)) (by simpa only [norm_neg,x] using hx1))
    _ ≤ x*(1-ρ)⁻¹/2+x := add_le_add hMajor le_rfl
    _ = C*x := by unfold C; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hC

include hf in
/-- The literal complex product converges to a nonzero number at every
parameter with real part above one, and is holomorphic on that half-plane. -/
theorem actual_oriented_selberg_euler_complex {s : ℂ} (hs : 1<s.re) :
    HasProd (fun p : Primitive Γ × ℕ => 1-Complex.exp (-(s+(p.2:ℂ))*(length Γ p.1:ℂ)))
        (actualOrientedSelbergEuler Γ s) ∧
      actualOrientedSelbergEuler Γ s≠0 ∧ AnalyticAt ℂ (actualOrientedSelbergEuler Γ) s := by
  obtain ⟨a,ha,has⟩ := exists_between hs
  obtain ⟨U,hU,hB⟩ := selberg_log_summable_bound Γ hf a ha
  let D := {z : ℂ | a<z.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  let f (p : Primitive Γ × ℕ) (z : ℂ) := Complex.log (1-selbergEulerExp Γ p z)
  have hp (z : ℂ) (hz : z∈D) : HasProd (fun p : Primitive Γ × ℕ => 1-selbergEulerExp Γ p z)
      (Complex.exp (∑' p,f p z)) := by
    have hS : Summable (fun p => f p z) := hU.of_norm_bounded (fun p=>hB p z hz)
    exact Complex.hasProd_of_hasSum_log (fun p h => by
      have hh := selberg_factor_re_pos Γ p (ha.trans hz)
      rw [h,Complex.zero_re] at hh
      exact (lt_irrefl _ hh)) hS.hasSum
  have hA (p : Primitive Γ × ℕ) : DifferentiableOn ℂ (f p) D := by
    intro z hz
    have hG : AnalyticAt ℂ (fun z : ℂ => 1-selbergEulerExp Γ p z) z := by
      unfold selbergEulerExp
      exact analyticAt_const.sub (((analyticAt_id.add analyticAt_const).neg.mul analyticAt_const).cexp)
    have hSlit : 1-selbergEulerExp Γ p z∈Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (selberg_factor_re_pos Γ p (ha.trans hz)))
    exact (hG.clog hSlit).differentiableAt.differentiableWithinAt
  have hSum : DifferentiableOn ℂ (fun z => ∑' p,f p z) D :=
    Complex.differentiableOn_tsum_of_summable_norm hU hA hD (fun p z hz=>hB p z hz)
  have hEq (z : ℂ) (hz : z∈D) : actualOrientedSelbergEuler Γ z=Complex.exp (∑' p,f p z) :=
    (hp z hz).tprod_eq
  have hS : s∈D := has
  refine ⟨hEq s hS ▸ hp s hS,?_,?_⟩
  · rw [hEq s hS]
    exact Complex.exp_ne_zero _
  · have hLocal := (hSum.analyticOnNhd hD s hS).cexp
    apply hLocal.congr
    filter_upwards [hD.mem_nhds hS] with z hz
    exact (hEq z hz).symm

include hf in
/-- Restriction of the complex product to the real convergent half-line. -/
theorem actual_oriented_selberg_euler_ofReal (s : ℝ) (hs : 1<s) :
    actualOrientedSelbergEuler Γ (s:ℂ)=(actualOrientedSelbergEulerReal Γ s:ℂ) := by
  obtain ⟨hR,_,_⟩ := actual_real_euler_product_log Γ hf s hs
  have hp := hR.tprod_eq
  have hT : HasProd (fun p : Primitive Γ × ℕ => (1-exp (-(s+(p.2:ℝ))*length Γ p.1))) (actualOrientedSelbergEulerReal Γ s) := by
    simpa only [actualOrientedSelbergEulerReal,hp] using hR
  have hC := hT.map Complex.ofRealHom Complex.continuous_ofReal
  change HasProd (fun p : Primitive Γ × ℕ =>
    ((1-exp (-(s+(p.2:ℝ))*length Γ p.1):ℝ):ℂ)) (actualOrientedSelbergEulerReal Γ s:ℂ) at hC
  have he : HasProd (fun p : Primitive Γ × ℕ => 1-selbergEulerExp Γ p (s:ℂ))
      (actualOrientedSelbergEulerReal Γ s:ℂ) := by
    simpa only [Function.comp_apply,selbergEulerExp,map_sub,map_one,Complex.ofReal_sub,Complex.ofReal_one,
      Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_natCast] using hC
  exact he.tprod_eq

include hf in
/-- An analytic germ with the correct real Euler values agrees with the
literal complex Euler product throughout the half-plane overlap. -/
theorem actual_oriented_selberg_euler_eventuallyEq_of_real (f : ℂ→ℂ)
    (hA : AnalyticAt ℂ f 1)
    (hSame : ∀ᶠ s : ℝ in 𝓝[Ioi (1:ℝ)] 1, f (s:ℂ)=(actualOrientedSelbergEulerReal Γ s:ℂ)) :
    ∀ᶠ s : ℂ in 𝓝[{z : ℂ | 1<z.re}] 1, f s=actualOrientedSelbergEuler Γ s := by
  obtain ⟨ε,hε,hεA⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  obtain ⟨δ,hδ,hδS⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hSame)
  let r := min ε δ
  have hr : 0<r := lt_min hε hδ
  let D := Metric.ball (1:ℂ) r ∩ {z : ℂ | 1<z.re}
  have hD : IsPreconnected D := ((convex_ball (1:ℂ) r).inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hA' : AnalyticOnNhd ℂ (f) D :=
    fun z hz=>hεA ((Metric.mem_ball.mp hz.1).trans_le (min_le_left _ _))
  have hE : AnalyticOnNhd ℂ (actualOrientedSelbergEuler Γ) D :=
    fun z hz=>(actual_oriented_selberg_euler_complex Γ hf hz.2).2.2
  let y : ℝ := 1+r/2
  have hy₀ : 1<y := by dsimp [y]; linarith
  have hyB : y∈Metric.ball (1:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy₀.le)]
    dsimp [y]
    linarith
  have hy : (y:ℂ)∈D := by
    refine ⟨?_,by simpa only [mem_ofPred_eq,Complex.ofReal_re] using hy₀⟩
    rwa [Metric.mem_ball,←Complex.ofReal_one,Complex.isometry_ofReal.dist_eq]
  have hT : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] y) (𝓝[≠] (y:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun he => ht (Complex.ofReal_inj.mp he)
  have hF : ∃ᶠ z : ℂ in 𝓝[≠] (y:ℂ),
      f z=actualOrientedSelbergEuler Γ z := by
    apply hT.frequently
    apply Filter.Eventually.frequently
    have hBall : Metric.ball (1:ℝ) r ∈ 𝓝[≠] y :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hyB)
    have hRight : Ioi (1:ℝ) ∈ 𝓝[≠] y :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hy₀)
    filter_upwards [hBall,hRight] with t ht ht'
    have hTlt : dist t 1 <δ := (Metric.mem_ball.mp ht).trans_le (min_le_right _ _)
    exact (hδS hTlt ht').trans (actual_oriented_selberg_euler_ofReal Γ hf t ht').symm
  have hEq := hA'.eqOn_of_preconnected_of_frequently_eq hE hD hy hF
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [Metric.ball_mem_nhds (1:ℂ) hr] with z hz hRe
  exact hEq (show z∈D from ⟨hz,hRe⟩)


include hf in
/-- The canonical germ has the original derivative and agrees with the
literal oriented complex product on the full overlap near one. -/
theorem actual_oriented_selberg_complex_local_continuation
    (hSmall : IntegrableOn (fun t => actualOrientedOrbitalHeatReal Γ t/t) (Ioo (0:ℝ) 1))
    (hExp : ∃ δ : ℝ, 0<δ ∧
      IntegrableOn (fun t=>exp (δ*t)*|(actualOrientedOrbitalHeatReal Γ t-1)/t|) (Ioi (1:ℝ))) :
    AnalyticAt ℂ (actualOrientedSelbergLocalAnalytic Γ) 1 ∧
      actualOrientedSelbergLocalAnalytic Γ 1=0 ∧
      HasDerivAt (actualOrientedSelbergLocalAnalytic Γ)
        (Complex.ofReal (exp (Real.eulerMascheroniConstant-orientedOrbitalHeatIntegral Γ))) 1 ∧
      ∀ᶠ s : ℂ in 𝓝[{z : ℂ | 1<z.re}] 1,
        actualOrientedSelbergLocalAnalytic Γ s=actualOrientedSelbergEuler Γ s := by
  obtain ⟨hA,hZero,hDer,hSame⟩ := actual_oriented_selberg_local_germ Γ hf hSmall hExp
  exact ⟨hA,hZero,hDer,actual_oriented_selberg_euler_eventuallyEq_of_real Γ hf _ hA hSame⟩

end WP.V5.Stage1.RegularizedHeat
