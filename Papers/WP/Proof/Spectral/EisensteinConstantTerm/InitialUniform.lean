import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSourceProposal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The original Eisenstein series is uniformly absolutely summable on
compact upstairs sets in its initial half-plane. Slice integration on
the actual period-one atlas therefore interchanges with the native coset sum. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Filter MeasureTheory Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

private def framedHeight (j : Fin C.count) (q : CuspCosets Γ C j) (z : ℍ) : ℝ :=
  ((C.scaling j)⁻¹ • ((q.out : Γ) : SL(2,ℝ)) • z).im

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem framedHeight_pos (j : Fin C.count) (q : CuspCosets Γ C j) (z : ℍ) :
    0 < framedHeight Γ C j q z :=
  UpperHalfPlane.im_pos _

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem framedHeight_continuous (j : Fin C.count) (q : CuspCosets Γ C j) :
    Continuous (framedHeight Γ C j q) := by
  exact UpperHalfPlane.continuous_im.comp
    ((isometry_smul ℍ (C.scaling j)⁻¹).continuous.comp
      (isometry_smul ℍ ((q.out : Γ) : SL(2,ℝ))).continuous)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Every original positive-height complex summand is continuous on
the actual upstairs hyperbolic plane. -/
theorem initialEisensteinTerm_continuous (j : Fin C.count) (s : ℂ) (q : CuspCosets Γ C j) :
    Continuous (fun z : ℍ => initialEisensteinTerm Γ C j s z q) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  change ContinuousAt (fun w : ℍ => (framedHeight Γ C j q w : ℂ)^s) z
  have hInner : ContinuousAt (fun w : ℍ => (framedHeight Γ C j q w : ℂ)) z :=
    (Complex.continuous_ofReal.comp (framedHeight_continuous Γ C j q)).continuousAt
  exact ContinuousAt.comp (f := fun w : ℍ => (framedHeight Γ C j q w : ℂ))
    (continuousAt_cpow_const (b := s)
      (Complex.ofReal_mem_slitPlane.mpr (framedHeight_pos Γ C j q z))) hInner

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- A single bound controls the ratio of the actual term norms, uniformly
over all original left peripheral cosets. -/
theorem initialEisensteinTerm_dist_le (j : Fin C.count) (s : ℂ) (hs : 0 ≤ s.re)
    (q : CuspCosets Γ C j) (z w : ℍ) (R : ℝ) (hR : dist z w ≤ R) :
    ‖initialEisensteinTerm Γ C j s z q‖ ≤
      Real.exp (R*s.re) * ‖initialEisensteinTerm Γ C j s w q‖ := by
  let g := (C.scaling j)⁻¹ * ((q.out : Γ) : SL(2,ℝ))
  have hIz : framedHeight Γ C j q z = (g • z).im := by
    simp only [framedHeight,g,mul_smul]
  have hIw : framedHeight Γ C j q w = (g • w).im := by
    simp only [framedHeight,g,mul_smul]
  have hZ := framedHeight_pos Γ C j q z
  have hW := framedHeight_pos Γ C j q w
  have h := UpperHalfPlane.im_le_im_mul_exp_dist (g • z) (g • w)
  rw [(isometry_smul ℍ g).dist_eq,←hIz,←hIw] at h
  have hRatio : framedHeight Γ C j q z ≤ framedHeight Γ C j q w * Real.exp R :=
    h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hR) hW.le)
  change ‖(framedHeight Γ C j q z : ℂ)^s‖ ≤
    Real.exp (R*s.re) * ‖(framedHeight Γ C j q w : ℂ)^s‖
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hZ,Complex.norm_cpow_eq_rpow_re_of_pos hW,
    Real.exp_mul,mul_comm (Real.exp R ^ s.re),←Real.mul_rpow hW.le (Real.exp_pos R).le]
  exact Real.rpow_le_rpow hZ.le hRatio hs

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The convergent original left-coset series in its initial half-plane. -/
def InitialEisensteinIdentification
    (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ) : Prop :=
  ∀ j s, 1 < s.re → ∀ z : ℍ, Summable (initialEisensteinTerm Γ C j s z) ∧
    E j s (OrbitSurface.projection Γ z) = ∑' q, initialEisensteinTerm Γ C j s z q

variable (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- In the original half-plane of summability, the actual pulled-back
Eisenstein series converges uniformly on each hyperbolic closed ball. -/
theorem initial_eisenstein_uniform_on_closedBall_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (w : ℍ) (R : ℝ) :
    TendstoUniformlyOn (fun (A : Finset (CuspCosets Γ C j)) z =>
        ∑ q ∈ A, initialEisensteinTerm Γ C j s z q)
      (fun z => E j s (OrbitSurface.projection Γ z)) atTop (closedBall w R) := by
  have hu := ((hE j s hs w).1.norm).mul_left (Real.exp (R*s.re))
  have hB (q : CuspCosets Γ C j) (z : ℍ) (hz : z ∈ closedBall w R) :
      ‖initialEisensteinTerm Γ C j s z q‖ ≤ Real.exp (R*s.re) * ‖initialEisensteinTerm Γ C j s w q‖ :=
    initialEisensteinTerm_dist_le Γ C j s (by linarith) q z w R (mem_closedBall.mp hz)
  simpa only [funext (fun z : ℍ => (hE j s hs z).2)] using tendstoUniformlyOn_tsum hu hB

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_uniform_on_closedBall (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (w : ℍ) (R : ℝ) :
    TendstoUniformlyOn (fun (A : Finset (CuspCosets Γ C j)) z =>
        ∑ q ∈ A, initialEisensteinTerm Γ C j s z q)
      (fun z => E j s (OrbitSurface.projection Γ z)) atTop (closedBall w R) :=
  initial_eisenstein_uniform_on_closedBall_of_initial Γ C E hE.1 j s hs w R

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The genuine horocyclic pullback is continuous at every positive height
throughout the original initial half-plane. -/
theorem initial_eisenstein_lift_continuous_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    Continuous (fun z : ℍ => E j s (OrbitSurface.projection Γ z)) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  have hc := (initial_eisenstein_uniform_on_closedBall_of_initial Γ C E hE j s hs w 1).continuousOn
    (Frequently.of_forall (fun A => continuousOn_finsetSum _ fun q _ =>
      (initialEisensteinTerm_continuous Γ C j s q).continuousOn))
  exact (hc w (mem_closedBall_self zero_le_one)).continuousAt (closedBall_mem_nhds w zero_lt_one)

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_lift_continuous (hE : EisensteinIdentification Γ C E)
    (j : Fin C.count) (s : ℂ) (hs : 1 < s.re) :
    Continuous (fun z : ℍ => E j s (OrbitSurface.projection Γ z)) :=
  initial_eisenstein_lift_continuous_of_initial Γ C E hE.1 j s hs

private theorem upperPoint_continuous (y : {y : ℝ // 0 < y}) :
    Continuous (fun x : ℝ => Cusps.upperPoint x y) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : ℝ => (x : ℂ) + (y.val : ℂ) * Complex.I)
  exact Complex.continuous_ofReal.add continuous_const

omit [IsCancelSMul Γ ℍ] in
/-- The actual width-one constant Fourier term is the sum of the
individual physical coset integrals on the initial half-plane. -/
theorem initial_eisenstein_horocycle_integral_hasSum_of_initial (hE : InitialEisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    HasSum (fun q : CuspCosets Γ C j =>
        ∫ x : ℝ in Icc (0 : ℝ) 1, initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q)
      (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) := by
  let Z := fun x : ℝ => C.scaling i • Cusps.upperPoint x y
  let U := Icc (0 : ℝ) 1
  let μ := volume.restrict U
  let T := fun (q : CuspCosets Γ C j) x => initialEisensteinTerm Γ C j s (Z x) q
  let w := Z 0
  have hZ : Continuous Z := (isometry_smul ℍ (C.scaling i)).continuous.comp (upperPoint_continuous y)
  obtain ⟨R,hR⟩ := (isCompact_Icc.image hZ).isBounded.subset_closedBall w
  let B := fun q : CuspCosets Γ C j => Real.exp (R*s.re) * ‖initialEisensteinTerm Γ C j s w q‖
  have hu : Summable B := ((hE j s hs w).1.norm).mul_left _
  have hInt (q : CuspCosets Γ C j) : Integrable (T q) μ :=
    ((initialEisensteinTerm_continuous Γ C j s q).comp hZ).continuousOn.integrableOn_compact isCompact_Icc
  have hBound (q : CuspCosets Γ C j) : ∀ᵐ x ∂μ, ‖T q x‖ ≤ B q := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx
    exact initialEisensteinTerm_dist_le Γ C j s (by linarith) q (Z x) w R
      (mem_closedBall.mp (hR (mem_image_of_mem _ hx)))
  have hVol : μ univ = 1 := by simp [μ,U,Real.volume_Icc]
  have hSum : Summable (fun q : CuspCosets Γ C j => ∫ x, ‖T q x‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun q => ?_) hu
    calc
      (∫ x, ‖T q x‖ ∂μ) ≤ ∫ _ : ℝ, B q ∂μ :=
        integral_mono_ae (hInt q).norm (integrable_const _) (hBound q)
      _ = B q := by
        rw [integral_const]
        change (μ univ).toReal * B q = B q
        rw [hVol,ENNReal.toReal_one,one_mul]
  have hE' (x : ℝ) : E j s (Cusps.horocyclePoint Γ (C.scaling i) x y) = ∑' q, T q x :=
    (hE j s hs (Z x)).2
  simp only [hE']
  exact hasSum_integral_of_summable_integral_norm hInt hSum

omit [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_horocycle_integral_hasSum (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    HasSum (fun q : CuspCosets Γ C j =>
        ∫ x : ℝ in Icc (0 : ℝ) 1, initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q)
      (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) :=
  initial_eisenstein_horocycle_integral_hasSum_of_initial Γ C E hE.1 i j s hs y

omit [IsCancelSMul Γ ℍ] in
theorem initial_eisenstein_horocycle_integral_tsum (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) (s : ℂ) (hs : 1 < s.re) (y : {y : ℝ // 0 < y}) :
    (∫ x : ℝ in Icc (0 : ℝ) 1, E j s (Cusps.horocyclePoint Γ (C.scaling i) x y)) =
      ∑' q : CuspCosets Γ C j,
        ∫ x : ℝ in Icc (0 : ℝ) 1, initialEisensteinTerm Γ C j s (C.scaling i • Cusps.upperPoint x y) q :=
  (initial_eisenstein_horocycle_integral_hasSum Γ C E hE i j s hs y).tsum_eq.symm

#print axioms initial_eisenstein_uniform_on_closedBall
#print axioms initial_eisenstein_lift_continuous
#print axioms initial_eisenstein_horocycle_integral_tsum

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
