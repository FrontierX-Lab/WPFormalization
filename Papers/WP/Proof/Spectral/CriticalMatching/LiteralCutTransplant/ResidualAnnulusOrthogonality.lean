import Papers.WP.Proof.Spectral.CriticalMatching.CutCuspBands.BandAtlasEquality
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspClasses
import Papers.WP.Proof.Spectral.CriticalMatching.FunnelSmoothFamily.LiteralCuspChoice
import Papers.WP.Proof.Spectral.Funnel.Energy.LiteralWaistLift

/-! The original transported depth-four annulus is an actual labelled
ambient cusp observation, hence absolutely orthogonal to cusp forms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelEnergyProof WP.V5.Spectral.FunnelPingPongProof
open WP.V5.Stage1.FunnelSmoothFamily WP.V5.Stage1.CuspFourier WP.V5.Stage1.CuspObservation
open WP.V5.Stage1.CutCuspBands
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem inverse_displacement_height (Y : ℝ) (hY : 0 < Y) :
    cuspCutHeight 1 (Real.arsinh (1/(2*Y)))=Real.log Y := by
  rw [cuspCutHeight,abs_one,Real.sinh_arsinh]
  congr 1
  field_simp

/-- On a complete physically labelled cusp atlas, the depth-four band in
any actual primitive normalized frame annihilates the entire cusp subspace. -/
theorem labelled_depth_four_annulus_cuspidal_orthogonal (Γ : SurfaceGroup) {n : ℕ}
    (C : LabelledCuspGeometry Γ n) [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    (γ : C.lift.group) (hγ : γ∈primitiveParabolics C.lift.group) (P : SL(2,ℝ))
    (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (hA : MeasurableSet (physicalCuspAnnulus C.lift.group P 4 (4*Real.exp 1)))
    (hfin : ActualPDE.surfaceArea C.lift.group (physicalCuspAnnulus C.lift.group P 4 (4*Real.exp 1))≠⊤) :
    normalizedObservationL2 C.lift.group (physicalCuspAnnulus C.lift.group P 4 (4*Real.exp 1)) hA hfin∈
      (Cusps.cuspidalSubspace C.atlas)ᗮ := by
  let Δ := C.lift.group
  let Y : ℝ := 4
  let Z : ℝ := 4*Real.exp 1
  let E := Real.arsinh (1/(2*Y))
  let e := Real.arsinh (1/(2*Z))
  have hy : 0 < Y := by unfold Y; norm_num
  have hz : 0 < Z := by unfold Z; positivity
  have hyz : Y < Z := by
    unfold Y Z
    have h := Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)
    linarith
  have he : 0 < e := by
    unfold e
    rw [←Real.arsinh_zero]
    exact Real.arsinh_strictMono (by positivity)
  have heE : e < E := Real.arsinh_strictMono
    (div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith))
  have hE : E < 1/4 := by
    have hh : Real.sinh E=1/8 := by
      unfold E Y
      rw [Real.sinh_arsinh]
      norm_num
    apply Real.sinh_strictMono.lt_iff_lt.mp
    rw [hh]
    linarith [Real.self_le_sinh_iff.mpr (by norm_num : (0:ℝ) ≤ 1/4)]
  let S := physicalCuspAnnulus Δ P Y Z
  let A := actualCuspBand Δ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  have heq : A=S := by
    unfold A e E
    rw [inverse_displacement_height Y hy,inverse_displacement_height Z hz]
    exact actualCuspBand_eq_physicalCuspAnnulus Δ γ P hf Y Z hy hz
  have hA' : MeasurableSet A := heq.symm ▸ hA
  have hf' : ActualPDE.surfaceArea Δ A≠⊤ := heq.symm ▸ hfin
  have hVec (B : Set (ActualPDE.Surface Δ)) (hB : MeasurableSet B)
      (hFinB : ActualPDE.surfaceArea Δ B≠⊤) (h : A=B) :
      normalizedObservationL2 Δ A hA' hf'=normalizedObservationL2 Δ B hB hFinB := by
    cases h
    rfl
  rw [←hVec S hA hfin heq]
  exact labelled_primitive_band_cuspidal_orthogonal Γ C γ hγ P hf e E he heE hE hA' hf'

/-- The actual first model cusp remains primitive in the original ambient
cut group, including the signed SL lift. Its transported band is in the
orthogonal complement of the ambient labelled cusp subspace. -/
theorem native_cut_depth_four_annulus_cuspidal_orthogonal (Γ : SurfaceGroup) {n : ℕ}
    (C : LabelledCuspGeometry Γ n) [DiscreteTopology C.lift.group] [IsCancelSMul C.lift.group ℍ]
    (s : Waist) (F : Finset (Classes.Primitive C.lift.group)) (z : ℍ)
    (hz : z∈cutOpen C.lift.group F)
    (ED : actualFunnelGroup s≃*pieceGroup C.lift.group F z) (A₀ : SL(2,ℝ))
    (hSign : ∀ g : actualFunnelGroup s,
      (ED g:SL(2,ℝ))=A₀*g*A₀⁻¹ ∨ (ED g:SL(2,ℝ))= -(A₀*g*A₀⁻¹)) :
    let w := 2*Real.cosh (s.val/4)
    let A := physicalCuspAnnulus C.lift.group (A₀*firstCuspFrame w) 4 (4*Real.exp 1)
    ∀ (hA : MeasurableSet A) (hfin : ActualPDE.surfaceArea C.lift.group A≠⊤),
      normalizedObservationL2 C.lift.group A hA hfin∈(Cusps.cuspidalSubspace C.atlas)ᗮ := by
  dsimp only
  let Δ := C.lift.group
  let w := 2*Real.cosh (s.val/4)
  let P := firstCuspFrame w
  let P' := A₀*P
  let a : actualFunnelGroup s := originalAElement w
  have hw : 2 < w := source_waist_parameter_gt_two s.val s.property
  have ha := originalA_primitive_parabolic w hw
  let γ := ED a
  have hFrame : inFrame P' γ=unipotent 1 ∨ inFrame P' γ=-unipotent 1 := by
    have hEq : P'⁻¹*(A₀*(a:SL(2,ℝ))*A₀⁻¹)*P'=inFrame P a := by
      unfold P' inFrame
      group
    have hf := firstCuspFrame_period_one w (by linarith)
    change inFrame P a=unipotent 1 at hf
    rcases hSign a with h | h
    · left
      unfold inFrame
      change P'⁻¹*(ED a:SL(2,ℝ))*P'=unipotent 1
      rw [h,hEq,hf]
    · right
      unfold inFrame
      change P'⁻¹*(ED a:SL(2,ℝ))*P'=-unipotent 1
      rw [h,mul_neg,neg_mul,hEq,hf]
  have hγ : γ∈primitiveParabolics (pieceGroup Δ F z) := by
    refine ⟨fun h=>ha.1 (ED.injective (h.trans ED.map_one.symm)),?_,?_⟩
    · rw [←trace_inFrame P' (γ:SL(2,ℝ))]
      exact signed_unipotent_abs_trace _ 1 hFrame
    · intro g m hm he
      apply ha.2.2 (ED.symm g) m hm
      apply ED.injective
      rw [map_pow,ED.apply_symm_apply]
      exact he
  let γ' := promotePieceParabolic Δ F z hz ⟨γ,hγ⟩
  exact labelled_depth_four_annulus_cuspidal_orthogonal Γ C γ'.val γ'.property P' hFrame

end WP.V5.Stage1.LiteralCutTransplant
