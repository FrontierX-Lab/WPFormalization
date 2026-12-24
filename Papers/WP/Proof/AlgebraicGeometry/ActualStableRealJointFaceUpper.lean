import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualTotalFrickeOrbifoldMeasure
import Papers.WP.Proof.Local.WeilPetersson.ActualOriginalLabelledCuspSource
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily

/-! A bounded representative of each twist, uniform down to a parabolic end. -/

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


def upper (L b : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.exp (L/2),b;0,(Real.exp (L/2))⁻¹], by
    simp [Matrix.det_fin_two,(Real.exp_pos _).ne']⟩

theorem continuous_upper : Continuous (fun p : ℝ × ℝ => upper p.1 p.2) := by
  apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> dsimp [upper] <;>
    fun_prop (disch := intro x; positivity)

private def width (L : ℝ) : ℝ := Real.exp (L/2) - (Real.exp (L/2))⁻¹

private theorem width_mono : StrictMono width := by
  intro x y h
  have he := Real.exp_strictMono (show x / 2 < y / 2 by linarith)
  exact sub_lt_sub he (by simpa only [one_div] using one_div_lt_one_div_of_lt (Real.exp_pos _) he)

private theorem width_zero : width 0 = 0 := by simp [width]

private theorem width_pos {L : ℝ} (hL : 0 < L) : 0 < width L :=
  width_zero ▸ width_mono hL

private theorem upper_conj (L : ℝ) (t : ℝ) :
    let u := unipotent (-(width L)⁻¹)
    u * D t * u⁻¹ = upper t (width t / width L) := by
  intro u
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  change u.val * (D t).val = (upper t _).val * u.val
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u,unipotent,diagonal_val,upper,Matrix.mul_apply,Fin.sum_univ_two,width,div_eq_mul_inv]
  ring

theorem upper_period {L : ℝ} (hL : 0 < L) (g : PSL2)
    (hg : q (upper L 1) = g * q (upper L 1) * g⁻¹) :
    ∃ (m : ℤ) (t b : ℝ), t ∈ Icc 0 L ∧ b ∈ Icc 0 1 ∧
      (q (upper L 1)) ^ m * g = q (upper t b) := by
  let u := q (unipotent (-(width L)⁻¹))
  have hf (t : ℝ) : u * q (D t) * u⁻¹ = q (upper t (width t / width L)) := by
    rw [← upper_conj L t,map_mul,map_mul,map_inv]
  have hl := hf L
  rw [div_self (width_pos hL).ne'] at hl
  let v := u⁻¹ * g * u
  have hv : q (D L) = v * q (D L) * v⁻¹ := by
    calc
      _ = u⁻¹ * q (upper L 1) * u := by rw [← hl]; group
      _ = _ := by rw [hg,← hl]; dsimp only [v]; group
  obtain ⟨m,t,ht,he⟩ := projective_axial_frame_reduce_by_period L hL v hv
  refine ⟨m,t,width t / width L,ht,⟨?_,?_⟩,?_⟩
  · exact div_nonneg (width_zero ▸ width_mono.monotone ht.1) (width_pos hL).le
  · exact (div_le_one (width_pos hL)).mpr (width_mono.monotone ht.2)
  change q (D t) = q (D L) ^ m * v at he
  have hm : q (upper L 1) ^ m = u * q (D L) ^ m * u⁻¹ := by
    change (q (upper L 1)) ^ m = MulAut.conj u (q (D L) ^ m)
    rw [map_zpow]
    exact congrArg (fun z : PSL2 => z ^ m) hl.symm
  rw [hm,← hf,he]
  dsimp only [v]
  group


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
