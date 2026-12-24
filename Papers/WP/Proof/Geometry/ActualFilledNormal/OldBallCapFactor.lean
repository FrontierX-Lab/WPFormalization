import Papers.WP.Proof.Geometry.ActualFilledNormal.OldWindowCusps
import Papers.WP.Proof.Geometry.ActualFilledNormal.OldBallCollar
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole

/-! Shallow old observations recover the literal cap and collar correction
factors, using physical marked parabolic actions, including reflections. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.ActualFilledNormal

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance capFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance capFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance capSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance capSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The physical period-one height read from the primitive parabolic
at the chosen lift, independent of the primitive orientation and SL sign. -/
def normalizedCuspHeightOfDisplacement (d : ℝ) : ℝ := 1 / (2 * Real.sinh (d/2))

/-- The exact old marked parabolic has a genuine deck-translated original
period-one cusp frame, with either of the two primitive orientations. -/
theorem original_labelled_parabolic_frame
    (j : Fin C.atlas.count) (a : primitiveParabolics C.lift.group)
    (ha : Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j) :
    ∃ (g : C.lift.group) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      ∀ w : ℍ, a.val • (((g : SL(2,ℝ)) * C.atlas.scaling j) • w) =
        ((g : SL(2,ℝ)) * C.atlas.scaling j) • (σ +ᵥ w) := by
  let G := C.lift.group
  let b : primitiveParabolics G := ⟨C.atlas.generator j,(generator_primitive C j).1,
    generator_abs_trace C j,(generator_primitive C j).2⟩
  have hb : sourceCuspEquiv C j = Quotient.mk (parabolicCuspSetoid G) b := sourceCuspEquiv_generator C j
  obtain ⟨g,hEq⟩ := (parabolicCuspClass_eq_iff G b a).mp (ha.trans hb).symm
  rcases hEq with h | h
  · refine ⟨g,1,Or.inl rfl,fun w => ?_⟩
    have hNormal := framed_parabolic_zpow (C.atlas.scaling j) (b.val : SL(2,ℝ)) 1
      (generator_signed_frame C j) (1:ℤ) w
    have hNormal' : (b.val : SL(2,ℝ)) • (C.atlas.scaling j • w) =
        C.atlas.scaling j • ((1:ℝ) +ᵥ w) := by simpa using hNormal
    change (a.val : SL(2,ℝ)) • (((g : SL(2,ℝ)) * C.atlas.scaling j) • w) =
      ((g : SL(2,ℝ)) * C.atlas.scaling j) • ((1:ℝ) +ᵥ w)
    rw [h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,hNormal']
  · refine ⟨g,-1,Or.inr rfl,fun w => ?_⟩
    have hNormal := framed_parabolic_zpow (C.atlas.scaling j) (b.val : SL(2,ℝ)) 1
      (generator_signed_frame C j) (-1:ℤ) w
    have hNormal' : (b.val : SL(2,ℝ))⁻¹ • (C.atlas.scaling j • w) =
        C.atlas.scaling j • ((-1:ℝ) +ᵥ w) := by simpa using hNormal
    change (a.val : SL(2,ℝ)) • (((g : SL(2,ℝ)) * C.atlas.scaling j) • w) =
      ((g : SL(2,ℝ)) * C.atlas.scaling j) • ((-1:ℝ) +ᵥ w)
    rw [h]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,hNormal']

/-- At the actual closed inner cusp the original global cap multiplier is
computed directly by the displacement of its true marked local primitive. -/
theorem capFactor_eq_of_visible_parabolic (j : Fin C.atlas.count)
    (a : primitiveParabolics C.lift.group)
    (ha : Quotient.mk (parabolicCuspSetoid C.lift.group) a = sourceCuspEquiv C j)
    (z : ℍ) (hd : dist z (a.val • z) ≤ 2 * normInnerCut) :
    capFactor C (OrbitSurface.projection C.lift.group z) =
      heightRatio (normalizedCuspHeightOfDisplacement (dist z (a.val • z))) := by
  obtain ⟨g,σ,hσ,hFrame⟩ := original_labelled_parabolic_frame C j a ha
  let P := (g : SL(2,ℝ)) * C.atlas.scaling j
  let w := P⁻¹ • z
  have hZ : P • w = z := smul_inv_smul _ _
  have hDisp : dist z (a.val • z) = 2 * Real.arsinh (1 / (2 * w.im)) := by
    rw [← hZ,hFrame w,(isometry_smul ℍ P).dist_eq,horizontal_displacement]
    have hAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    rw [hAbs]
  have hInv : normalizedCuspHeightOfDisplacement (dist z (a.val • z)) = w.im := by
    rw [hDisp,normalizedCuspHeightOfDisplacement, show
      2 * Real.arsinh (1/(2*w.im))/2 = Real.arsinh (1/(2*w.im)) by ring,
      Real.sinh_arsinh]
    field_simp [w.im_ne_zero]
  have hLower : uniformHeight normInnerCut ≤ w.im := by
    have hS : 1 / (2*w.im) ≤ Real.sinh normInnerCut := by
      rw [hDisp] at hd
      apply Real.arsinh_le_arsinh.mp
      rw [Real.arsinh_sinh]
      linarith
    rw [uniformHeight, div_le_iff₀ (by positivity [Real.sinh_pos_iff.mpr normInnerCut_pos])]
    have h := (div_le_iff₀ (show 0 < 2*w.im by positivity [w.im_pos])).mp hS
    nlinarith only [h]
  have hOuter : uniformHeight outerCut < w.im := by
    have hlt : uniformHeight outerCut < uniformHeight normInnerCut := by
      unfold uniformHeight
      apply one_div_lt_one_div_of_lt
      · positivity [Real.sinh_pos_iff.mpr normInnerCut_pos]
      · exact mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr
          (normInnerCut_le_outer.trans_lt (by norm_num))) (by norm_num)
    exact hlt.trans_le hLower
  have hPt : heightPoint C j w.re ⟨w.im,w.im_pos⟩ = OrbitSurface.projection C.lift.group z := by
    have hw : Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩ = w := by
      apply UpperHalfPlane.ext
      exact Complex.re_add_im (w:ℂ)
    change OrbitSurface.projection C.lift.group (C.atlas.scaling j • Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩) = _
    rw [hw,← hZ,show P • w = (g : SL(2,ℝ)) • (C.atlas.scaling j • w) from mul_smul _ _ _]
    exact (OrbitSurface.projection_smul C.lift.group g _).symm
  rw [← hPt,capFactor_eq_single C j _ (heightPoint_mem_outer C j w.re ⟨w.im,w.im_pos⟩ hOuter),
    relativeFactor_heightPoint C j w.re ⟨w.im,w.im_pos⟩ hOuter,hInv]

end WP.V5.Spectral.CuspRelative
