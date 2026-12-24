import Papers.WP.Proof.Spectral.Hecke.Group.CuspTrimHeights
import Papers.WP.Proof.Spectral.Hecke.Group.TruncatedPolygonMetric
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspAnnularMean

/-! The two actual depth-four cusp traces and their logarithmic distance. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FunnelSmoothFamily WP.V5.Spectral.FunnelModes
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelCuffProof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane

/-- The actual second original cusp translation. -/
def originalBElement (w : ℝ) : twoParabolicSLGroup w :=
  ⟨parabolicB w,Subgroup.subset_closure (Or.inr rfl)⟩

/-- The second source cusp is primitive on the full actual group, by the
same integer exponent-sum criterion as for the first cusp. -/
theorem originalB_primitive_parabolic (w : ℝ) (hw : 2<w) :
    originalBElement w∈primitiveParabolics (twoParabolicSLGroup w) := by
  have hB : sourceHom w (FreeGroup.of false)=parabolicB w := by
    change FreeGroup.lift (sourceGenerator w) (FreeGroup.of false)=parabolicB w
    rw [FreeGroup.lift_apply_of]
    rfl
  have hne : originalBElement w≠1 := by
    intro he
    apply free_B_primitive.1
    apply sourceHom_injective w hw
    have he' := congrArg Subtype.val he
    change parabolicB w=1 at he'
    simpa only [hB,map_one] using he'
  refine ⟨hne,?_,?_⟩
  · change |Matrix.trace (parabolicB w).val|=2
    delta parabolicB
    norm_num [Matrix.trace_fin_two]
  · intro b m hm he
    have hb : (b:SL(2,ℝ))∈(sourceHom w).range := by
      rw [sourceHom_range]
      exact b.property
    obtain ⟨v,hv⟩ := hb
    apply free_B_primitive.2 v m hm
    apply sourceHom_injective w hw
    rw [map_pow,hv,hB]
    exact congrArg Subtype.val he

/-- Both canonical normalized cusp boundary lifts have hyperbolic distance
at most the same common logarithmic radius as the actual core and funnel. -/
theorem depth_four_horocycle_lift_log_distance (w : ℝ) (hw : 3≤w)
    (t : ℝ) (ht : t∈Ico (0:ℝ) 1) :
    let u := logarithmicCuspPoint 4 (by norm_num) (0,t)
    dist (firstCuspFrame w • u) UpperHalfPlane.I≤Real.log 36+6*Real.log w ∧
      dist (secondCuspFrame w • u) UpperHalfPlane.I≤Real.log 36+6*Real.log w := by
  dsimp only
  let u := logarithmicCuspPoint 4 (by norm_num) (0,t)
  let z := firstCuspFrame w • u
  have hw₀ : 0<w := by linarith
  have hU : u.im=4 := by change 4*Real.exp 0=4; simp
  have hUR : u.re=t := rfl
  have he := firstCuspFrame_action w hw₀ u
  have hx : z.re=w*t := by
    have h := congrArg Complex.re he
    simpa only [coe_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hUR] using h
  have hy : z.im=4*w := by
    have h := congrArg Complex.im he
    simpa only [coe_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,hU,
      mul_comm w 4] using h
  have hx' : |z.re|≤(2*w)/2 := by
    rw [hx,abs_of_nonneg (mul_nonneg hw₀.le ht.1)]
    have h := mul_le_mul_of_nonneg_left ht.2.le hw₀.le
    linarith
  have hD : dist z UpperHalfPlane.I≤Real.log 36+2*Real.log (2*w) :=
    hecke_truncated_rectangle_dist_I (2*w) (by linarith) z hx'
      (by rw [hy]; linarith) (by rw [hy]; linarith)
  have hL : Real.log 2≤Real.log w := Real.log_le_log (by norm_num) (by linarith)
  have hLn : 0≤Real.log w := Real.log_nonneg (by linarith)
  have h₁ : dist z UpperHalfPlane.I≤Real.log 36+6*Real.log w := by
    rw [Real.log_mul (by norm_num) hw₀.ne'] at hD
    linarith
  refine ⟨h₁,?_⟩
  change dist ((heckeInversion*firstCuspFrame w) • u) UpperHalfPlane.I≤_
  rw [mul_smul]
  simpa only [z,inversion_fixes_I] using
    ((isometry_smul ℍ heckeInversion).dist_eq z UpperHalfPlane.I).le.trans h₁

end WP.V5.Spectral.HeckeIndexTwoProof
