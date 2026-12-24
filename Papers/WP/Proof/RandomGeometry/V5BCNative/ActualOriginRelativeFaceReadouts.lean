import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIntrinsicLambdaRatios
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanDegeneration
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The actual positive chord and retained width formulas depend only on
relative contact coordinates. The omitted coordinate is always an original contact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

/-- The actual angular coordinate of a positive contact after moving its
original nearest-site center to the reference point. -/
def actualOriginContactAngle (w : ℍ) (M : SL(2, ℝ)) : ℝ :=
  Complex.arg (originKleinPole (M * w.toSL2R))

private theorem actual_origin_unit_chord_eq_abs_half_angle (u v : ℂ)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ‖u-v‖ = 2 * |Real.sin ((Complex.arg v - Complex.arg u) / 2)| := by
  have hExp (x : ℂ) (hx : ‖x‖ = 1) : Complex.exp (Complex.I * (Complex.arg x : ℂ)) = x := by
    rw [mul_comm]
    simpa only [hx,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I x
  let a := Complex.arg u
  let b := Complex.arg v
  have hFact : Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a) =
      Complex.exp (Complex.I * a) * (Complex.exp (Complex.I * ((b-a : ℝ) : ℂ)) - 1) := by
    rw [mul_sub,mul_one,←Complex.exp_add]
    push_cast
    congr 2
    ring
  calc
    ‖u-v‖ = ‖Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a)‖ := by
      rw [hExp v hv,hExp u hu,←norm_neg,neg_sub]
    _ = _ := by
      rw [hFact,norm_mul,hExp u hu,hu,one_mul,Complex.norm_exp_I_mul_ofReal_sub_one,
        Real.norm_eq_abs,abs_mul,show |(2 : ℝ)| = 2 by norm_num]

/-- Every actual positive-face edge is its normalized true angular chord
multiplied by the common decoration factor of the original nearest sites. -/
theorem actual_origin_positive_contact_lambda_eq_relative_angle
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P : SL(2, ℝ)) (w : ℍ) (a b c : Γ)
    (ha : ActualOriginNearest Γ P w a) (hb : ActualOriginNearest Γ P w b)
    (hc : ActualOriginNearest Γ P w c) :
    let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
    let d := originKleinDecoration (M c * w.toSL2R)
    let t (g : Γ) := actualOriginContactAngle w (M g) - actualOriginContactAngle w (M c)
    actualOriginPhysicalLambda (M a) (M b) = d⁻¹ * (2 * |Real.sin ((t b-t a)/2)|) := by
  intro M d t
  have hA : originKleinDecoration (M a * w.toSL2R) = d :=
    actual_origin_normalized_nearest_decorations_eq Γ P w.toSL2R w
      (UpperHalfPlane.toSL2R_smul_I w) a c ha hc
  have hB : originKleinDecoration (M b * w.toSL2R) = d :=
    actual_origin_normalized_nearest_decorations_eq Γ P w.toSL2R w
      (UpperHalfPlane.toSL2R_smul_I w) b c hb hc
  rw [←actual_origin_physical_lambda_right_frame _ _ w.toSL2R,
    actual_origin_physical_lambda_eq_normalized_chord _ _ d (originKleinDecoration_pos _) hA hB,
    actual_origin_unit_chord_eq_abs_half_angle _ _
      (originKleinPole_norm _) (originKleinPole_norm _)]
  rw [show t b-t a = actualOriginContactAngle w (M b)-actualOriginContactAngle w (M a) by
    dsimp only [t]; ring,div_eq_mul_inv,mul_comm]
  rfl

/-- Omitting one original contact leaves exactly its finite cardinal minus
one coordinates, each read relative to that same physical anchor. -/
theorem actual_origin_finite_relative_contact_coordinates {α : Type*} [Fintype α]
    (a : α) (f : α → ℝ) :
    ∃ (e : Option (Fin (Fintype.card α-1)) ≃ α) (x : Fin (Fintype.card α-1) → ℝ),
      e none = a ∧ ∀ j, f (e j) - f a = j.elim 0 x := by
  classical
  let I := {j : α // j ≠ a}
  have hCard := Fintype.card_congr (Equiv.optionSubtypeNe a)
  rw [Fintype.card_option] at hCard
  have hI : Fintype.card I = Fintype.card α-1 := by
    change Fintype.card {j : α // j ≠ a} = Fintype.card α-1
    omega
  let j : Fin (Fintype.card α-1) ≃ I := (Fintype.equivFinOfCardEq hI).symm
  let u := (Equiv.optionCongr j).trans (Equiv.optionSubtypeNe a)
  have hU : u none = a := rfl
  refine ⟨u,fun i => f (u (some i)) - f a,hU,?_⟩
  rintro (_ | l)
  · change f (u none) - f a = 0
    rw [hU,sub_self]
  · rfl

/-- An original retained triangle whose first finite corner is in the
fixed half-open period uses either two period points or one true wrap. -/
theorem actual_origin_period_pair_relative_width
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (P Q : SL(2, ℝ)) (p f : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r a b c : ℝ) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    a ∈ E → b ∈ E → a ∈ Ico 0 1 → a < b → (∀ t ∈ E, ¬ (a < t ∧ t < b)) →
    ∃ (v : ℝ) (m : ℕ), v ∈ E ∩ Ico 0 1 ∧ m ≤ 1 ∧ b-a = (v-c)-(a-c)+m := by
  intro E ha hb haP hab hAdj
  have hB : b ≤ a+1 := by
    apply le_of_not_gt
    intro h
    have hA : a+1 ∈ E := by simpa only [Int.cast_one] using
      actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a ha 1
    exact hAdj _ hA ⟨lt_add_one _,h⟩
  by_cases hb' : b < 1
  · refine ⟨b,0,⟨hb,haP.1.trans hab.le,hb'⟩,by decide,?_⟩
    push_cast
    ring
  · have hV : b-1 ∈ E := by
      simpa only [Int.cast_neg,Int.cast_one,sub_eq_add_neg] using
        actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r b hb (-1)
    refine ⟨b-1,1,⟨hV,by linarith only [le_of_not_gt hb'],by linarith only [hB,haP.2]⟩,by decide,?_⟩
    push_cast
    ring

end WP.V5.Brownian.BC
