import Papers.WP.Proof.Geometry.ActualUniformInjectivity.ThickProtection.Frames

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivity
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspRelative
open WP.V5.Task2.CriticalMoving Set Metric
open scoped UpperHalfPlane MatrixGroups

/-- A fixed ORIGINAL depth strictly between the actual modification cut
and the original stock cutoff; its height ratio is exactly four thirds. -/
def protectedCuspDepth : ℝ := Real.arsinh ((2/3:ℝ)*Real.sinh fillCut)

lemma protectedCuspDepth_positive : 0<protectedCuspDepth := by
  apply Real.arsinh_pos_iff.mpr
  positivity [Real.sinh_pos_iff.mpr fillCut_pos]

lemma protectedCuspDepth_lt_fill : protectedCuspDepth<fillCut := by
  apply Real.sinh_strictMono.lt_iff_lt.mp
  rw [protectedCuspDepth,Real.sinh_arsinh]
  nlinarith [Real.sinh_pos_iff.mpr fillCut_pos]

lemma innerCut_lt_protectedCuspDepth : normInnerCut<protectedCuspDepth := by
  apply Real.sinh_strictMono.lt_iff_lt.mp
  unfold normInnerCut protectedCuspDepth
  rw [Real.sinh_arsinh,Real.sinh_arsinh]
  change Real.sinh fillCut/2<(2/3:ℝ)*Real.sinh fillCut
  nlinarith [Real.sinh_pos_iff.mpr fillCut_pos]

lemma protectedCuspHeight_ratio :
    uniformHeight normInnerCut=(4/3:ℝ)*uniformHeight protectedCuspDepth := by
  unfold uniformHeight normInnerCut protectedCuspDepth
  rw [Real.sinh_arsinh,Real.sinh_arsinh]
  change 1/(2*(Real.sinh fillCut/2))=(4/3:ℝ)*(1/(2*((2/3:ℝ)*Real.sinh fillCut)))
  field_simp [(Real.sinh_pos_iff.mpr fillCut_pos).ne']
  ring

variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Actual membership in the ORIGINAL tail from ANY deck-translated
source frame. Angular reduction uses the actual period-one point graph. -/
lemma mem_tail_of_translated_height (j : Fin C.atlas.count) (g : C.lift.group)
    (d : ℝ) (hd : 0<d) (x : ℍ)
    (hy : uniformHeight d<((((g:SL(2,ℝ))*C.atlas.scaling j)⁻¹) • x).im) :
    OrbitSurface.projection C.lift.group x∈range (uniformTail C j d hd) := by
  let P := (g:SL(2,ℝ))*C.atlas.scaling j
  let y := P⁻¹ • x
  let yy : {y : ℝ // 0<y} := ⟨y.im,y.im_pos⟩
  have hperiod : Function.Periodic (fun t : ℝ => Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) t yy) 1 :=
    fun t => C.atlas.periodOne j t yy
  have hp := hperiod.sub_int_mul_eq (x:=y.re) (Int.floor y.re)
  have hred : Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) (Int.fract y.re) yy=
      Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) y.re yy := by
    simpa only [Int.fract,mul_one] using hp
  refine ⟨⟨(Int.fract y.re,y.im),⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hy⟩,?_⟩
  change Cusps.horocyclePoint C.lift.group (C.atlas.scaling j) (Int.fract y.re) yy=_
  rw [hred]
  have hpoint : Cusps.upperPoint y.re yy=y := by
    apply UpperHalfPlane.ext
    exact Complex.re_add_im (y:ℂ)
  change OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint y.re yy)=_
  rw [hpoint]
  calc
    _ = OrbitSurface.projection C.lift.group ((g:SL(2,ℝ)) • (C.atlas.scaling j • y)) :=
      (OrbitSurface.projection_smul C.lift.group g _).symm
    _ = _ := by
      apply congrArg (OrbitSurface.projection C.lift.group)
      rw [←mul_smul]
      change P • (P⁻¹ • x)=x
      exact smul_inv_smul P x

/-- The fixed protected-height gap keeps the ENTIRE original cusp
modification inactive on the SAME old H2 ball, for all labels at once. -/
theorem cap_factor_one_near_thick (x w : ℍ)
    (hx : ∀j : Fin C.atlas.count, OrbitSurface.projection C.lift.group x∉
      range (uniformTail C j protectedCuspDepth protectedCuspDepth_positive))
    (hw : dist x w<protectionRadius) : capFactor C (OrbitSurface.projection C.lift.group w)=1 := by
  apply capFactor_eq_one C
  intro j hj
  rw [←uniform_tail_range C j normInnerCut normInnerCut_pos] at hj
  obtain ⟨p,hp⟩ := hj
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff C.lift.group
    (tailLift C j normInnerCut normInnerCut_pos p) w).mp hp
  change (g:SL(2,ℝ)) • tailLift C j normInnerCut normInnerCut_pos p=w at hg
  let P := (g:SL(2,ℝ))*C.atlas.scaling j
  have hwP : P⁻¹ • w=Cusps.upperPoint p.val.1
      ⟨p.val.2,lt_trans (uniform_height_pos normInnerCut normInnerCut_pos) p.property.2⟩ := by
    have h : w=P • Cusps.upperPoint p.val.1
        ⟨p.val.2,lt_trans (uniform_height_pos normInnerCut normInnerCut_pos) p.property.2⟩ := by
      simpa only [tailLift,P,mul_smul] using hg.symm
    rw [h,inv_smul_smul]
  have hxP : (P⁻¹ • x).im≤uniformHeight protectedCuspDepth := by
    by_contra hn
    exact hx j (mem_tail_of_translated_height C j g protectedCuspDepth
      protectedCuspDepth_positive x (lt_of_not_ge hn))
  have h := UpperHalfPlane.im_le_im_mul_exp_dist (P⁻¹ • w) (P⁻¹ • x)
  rw [(isometry_smul ℍ P⁻¹).dist_eq,dist_comm w x,hwP] at h
  have hheight : p.val.2≤uniformHeight protectedCuspDepth*Real.exp (dist x w) :=
    by simpa [Cusps.upperPoint,UpperHalfPlane.im] using
      h.trans (mul_le_mul_of_nonneg_right hxP (Real.exp_pos _).le)
  have hExp := exp_dist_lt_four_thirds hw
  have hpgt := p.property.2
  have hY := uniform_height_pos protectedCuspDepth protectedCuspDepth_positive
  have hmul := mul_lt_mul_of_pos_left hExp hY
  rw [mul_comm (uniformHeight protectedCuspDepth) (4/3:ℝ),←protectedCuspHeight_ratio] at hmul
  linarith
end WP.V5.Spectral.UniformInjectivity
