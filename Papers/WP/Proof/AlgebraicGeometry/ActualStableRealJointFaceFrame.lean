import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceUpper

/-! An upper triangular coordinate frame continuous across a cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Topology
open scoped MatrixGroups Pointwise

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP.TraceCoordinates
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar (diagonal_val)

local notation "q" => (QuotientGroup.mk' _ : SL(2, ℝ) →* PSL2)
local notation "D" => WP.Geometry.HyperbolicModel.Axial.diagonal


private def frameMatrix (B : SL(2, ℝ)) (L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let v := Real.sqrt (B 0 1)
  !![v,0;(B 1 1 - (Real.exp (L/2))⁻¹) / v,v⁻¹]

def frame (B : SL(2, ℝ)) (L : ℝ) : SL(2, ℝ) :=
  if h : 0 < B 0 1 then
    ⟨frameMatrix B L, by
      simp [Matrix.det_fin_two,frameMatrix,(Real.sqrt_pos.mpr h).ne']⟩
  else 1

theorem conjugates (B : SL(2, ℝ)) (L : ℝ) (hb : 0 < B 0 1)
    (hT : Matrix.trace B.val = 2 * Real.cosh (L / 2)) :
    B = frame B L * upper L 1 * (frame B L)⁻¹ := by
  let a := Real.exp (L/2)
  let v := Real.sqrt (B 0 1)
  let d := B 1 1
  have hsq : v ^ 2 = B 0 1 := Real.sq_sqrt hb.le
  have hV : v ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hA : a ≠ 0 := (Real.exp_pos _).ne'
  have ht : B 0 0 + d = a + a⁻¹ := by
    rw [Matrix.trace_fin_two,Real.cosh_eq,Real.exp_neg] at hT
    dsimp only [a,d]
    linarith
  have hdet : B 0 0 * d - B 0 1 * B 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using B.property
  have h00 : B 0 0 * v + B 0 1 * ((d - a⁻¹) / v) = v * a := by
    rw [← hsq]
    field_simp [hV]
    linear_combination a * ht + mul_inv_cancel₀ hA
  have h01 : B 0 1 * v⁻¹ = v := by rw [← hsq]; field_simp
  have h10 : B 1 0 * v + d * ((d - a⁻¹) / v) = (d - a⁻¹) / v * a := by
    have haux : B 1 0 * v^2 + d * (d - a⁻¹) = (d - a⁻¹) * a := by
      rw [hsq]
      linear_combination d * ht - hdet + inv_mul_cancel₀ hA
    apply mul_right_cancel₀ hV
    convert haux using 1 <;> field_simp
  have h11 : d * v⁻¹ = (d - a⁻¹) / v + v⁻¹ * a⁻¹ := by ring
  have hf : (frame B L).val = frameMatrix B L := by simp only [frame,dite_eq_left hb]
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  change B.val * (frame B L).val = (frame B L).val * (upper L 1).val
  rw [hf]
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [frameMatrix,upper,Matrix.mul_apply,Fin.sum_univ_two,d,a,v] using h00
  · simpa [frameMatrix,upper,Matrix.mul_apply,Fin.sum_univ_two,d,a,v] using h01
  · simpa [frameMatrix,upper,Matrix.mul_apply,Fin.sum_univ_two,d,a,v] using h10
  · simpa [frameMatrix,upper,Matrix.mul_apply,Fin.sum_univ_two,d,a,v] using h11

theorem frame_continuous {X : Type*} [TopologicalSpace X] {B : X → SL(2, ℝ)}
    {L : X → ℝ} {x : X} (hB : ContinuousAt B x) (hL : ContinuousAt L x)
    (h : 0 < B x 0 1) : ContinuousAt (fun s => frame (B s) (L s)) x := by
  have hE (i j : Fin 2) : ContinuousAt (fun s => B s i j) x := by
    have h : Continuous (fun C : SL(2, ℝ) => C i j) := by fun_prop
    exact h.continuousAt.comp' hB
  have hv := Real.continuous_sqrt.continuousAt.comp' (hE 0 1)
  have hn : ∀ᶠ s in 𝓝 x, 0 < B s 0 1 := (hE 0 1).tendsto.eventually (lt_mem_nhds h)
  apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
  have hM : ContinuousAt (fun s => frameMatrix (B s) (L s)) x := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j
    · exact hv
    · exact continuousAt_const
    · exact ((hE 1 1).sub ((Real.continuous_exp.continuousAt.comp'
        (hL.div_const 2)).inv₀ (Real.exp_pos _).ne')).div hv
        (Real.sqrt_pos.mpr h).ne'
    · exact hv.inv₀ (Real.sqrt_pos.mpr h).ne'
  exact hM.congr (hn.mono fun s hs => by
    simp only [Function.comp_apply,frame,dite_eq_left hs])

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
