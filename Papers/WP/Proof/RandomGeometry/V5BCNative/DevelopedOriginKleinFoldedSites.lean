import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSiteSupport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles

/-! The other cusp on each folded ideal triangle is a genuine
undecorated vertex for the original origin-site support comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier

/-- Different cusp labels have disjoint original ideal-point orbits.
A common pole would make a cross-cusp comparison upper triangular and
contradict the original distinct-cusp height bound. -/
theorem actual_labelled_cusp_klein_poles_ne {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i j : Fin n) (hij : i ≠ j) (a b : C.lift.group) :
    let P := C.atlas.scaling (C.labels i)
    let Q := C.atlas.scaling (C.labels j)
    originKleinPole (P⁻¹*((a⁻¹ : C.lift.group):SL(2,ℝ))) ≠
      originKleinPole (Q⁻¹*((b⁻¹ : C.lift.group):SL(2,ℝ))) := by
  intro P Q h
  let Δ := C.lift.group
  let : DiscreteTopology Δ := C.discrete
  let : IsCancelSMul Δ ℍ := C.free
  let M := P⁻¹*((a⁻¹ : Δ):SL(2,ℝ))
  let N := Q⁻¹*((b⁻¹ : Δ):SL(2,ℝ))
  let H := Q⁻¹*((b⁻¹*a : Δ):SL(2,ℝ))*P
  let p := C.atlas.generator (C.labels i)
  let q := C.atlas.generator (C.labels j)
  have hP := atlas_generator_primitive Δ C.atlas (C.labels i)
  have hQ := atlas_generator_primitive Δ C.atlas (C.labels j)
  have hf := atlas_generator_signed_frame Δ C.atlas (C.labels i)
  have hg := atlas_generator_signed_frame Δ C.atlas (C.labels j)
  have hGen (k : Fin n) : C.lift.equivalence (C.atlas.generator (C.labels k)) =
      C.peripheral.generator k := Subtype.ext (C.generator_eq k).symm
  have hDistinct : ¬ ∃ c : Δ, q = c*p*c⁻¹ ∨ q = c*p⁻¹*c⁻¹ := by
    rintro ⟨c,hc | hc⟩
    · exact C.peripheral.distinct i j hij ⟨C.lift.equivalence c,Or.inl
        (by simpa only [p,q,map_mul,map_inv,hGen] using congrArg C.lift.equivalence hc)⟩
    · exact C.peripheral.distinct i j hij ⟨C.lift.equivalence c,Or.inr
        (by simpa only [p,q,map_mul,map_inv,hGen] using congrArg C.lift.equivalence hc)⟩
  have hH : H = N*M⁻¹ := by
    simp only [H,M,N,Subgroup.coe_inv,Subgroup.coe_mul]
    group
  have hzero : H 1 0 = 0 := by
    rw [hH]
    apply (kleinAction_I_iff_lower_zero _).mp
    change originKleinPole M = originKleinPole N at h
    rw [originKleinPole_eq_actual_ideal_point M,originKleinPole_eq_actual_ideal_point N] at h
    have he := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ N)) h
    have hI : Complex.I ∈ Metric.closedBall (0:ℂ) 1 := by norm_num [Metric.mem_closedBall,dist_eq_norm]
    rw [←slKleinAction_mul_closed _ _ hI,←slKleinAction_mul_closed _ _ hI,mul_inv_cancel] at he
    rw [he]
    simpa only [map_one] using (kleinAction_one_closed hI)
  obtain ⟨z,hz,hHz⟩ := exists_high_point_upper H hzero 1 one_pos
  have hUp := actual_unit_cusp_distinct_translate_height Δ P Q p q (b⁻¹*a)
    hP hQ hf hg hDistinct z
  change (H • z).im ≤ z.im⁻¹ at hUp
  exact (hUp.trans (inv_le_one_of_one_le₀ hz.le)).not_gt hHz

/-- At every original folded tile, its leaf ideal point belongs to the
labelled leaf cusp and is outside the original origin-site orbit. -/
theorem actual_finite_folded_leaf_klein_corner (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (j : Fin (t.val.1.numLeaves+1)) :
    let B := R.geometry.atlas.chart (R.leafLabels j).val
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels i)
    ∃ S : SL(2,ℝ), (QuotientGroup.mk S:PSL2) = B ∧ ∀ a : R.cusps.lift.group,
      originKleinPole (P⁻¹*((a⁻¹ : R.cusps.lift.group):SL(2,ℝ))) ≠
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) Complex.I := by
  intro B i P
  let Δ := R.cusps.lift.group
  let k : Fin (t.val.1.numLeaves+2) := ⟨j.val,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels k)
  obtain ⟨S,hS⟩ := QuotientGroup.mk_surjective B
  have hEq (z : ℍ) : 1/(A⁻¹ • z).im = 1/(S⁻¹ • z).im := by
    have hz := actual_finite_leaf_cusp_frame_height_eq t R j z
    change (A⁻¹ • z).im = (B⁻¹ • z).im at hz
    rw [←hS,←QuotientGroup.mk_inv,mk_smul] at hz
    rw [hz]
  have hPole := (originKleinPole_eq_of_scaled_height S⁻¹ A⁻¹ one_pos hEq).1
  rw [originKleinPole_eq_actual_ideal_point S⁻¹,inv_inv] at hPole
  refine ⟨S,hS,fun a => ?_⟩
  rw [hPole]
  have hNe : i ≠ k := by
    intro h
    have he := congrArg Fin.val h
    dsimp only [i,k] at he
    omega
  simpa only [inv_one,Subgroup.coe_one,mul_one] using
    (actual_labelled_cusp_klein_poles_ne R.cusps i k hNe a (1:Δ))

end WP.V5.Brownian.BC
