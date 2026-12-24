import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDecorationWitness
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNearestCore
import Mathlib.Analysis.Complex.Trigonometric

/-! The physical decorated edge readouts of the positive faces and retained
null fans, written using the original lower-row cusp determinants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicCusps WP.V5.Stage1.CuspFourier

namespace WP.V5.Brownian.BC

/-- The unsigned determinant of the true decorated cusp rows. -/
def actualOriginPhysicalLambda (M N : SL(2, ℝ)) : ℝ :=
  |M 1 0 * N 1 1 - M 1 1 * N 1 0|

/-- One common physical change of SL frame preserves each original edge readout. -/
theorem actual_origin_physical_lambda_right_frame (M N Q : SL(2, ℝ)) :
    actualOriginPhysicalLambda (M * Q) (N * Q) = actualOriginPhysicalLambda M N := by
  have h := Q.det_coe
  rw [Matrix.det_fin_two] at h
  unfold actualOriginPhysicalLambda
  congr 1
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  calc
    _ = (M 1 0 * N 1 1 - M 1 1 * N 1 0) *
        (Q 0 0 * Q 1 1 - Q 0 1 * Q 1 0) := by ring
    _ = _ := by rw [h,mul_one]

/-- In a common physical frame with equal decorations, the original edge
readout is the Klein chord length divided by the common decoration. -/
theorem actual_origin_physical_lambda_eq_normalized_chord (M N : SL(2, ℝ))
    (d : ℝ) (hd : 0 < d) (hM : originKleinDecoration M = d) (hN : originKleinDecoration N = d) :
    actualOriginPhysicalLambda M N = ‖originKleinPole M - originKleinPole N‖ / d := by
  let U := originKleinPole M
  let V := originKleinPole N
  let c := M 1 0 * N 1 1 - M 1 1 * N 1 0
  have hU : ‖U‖ = 1 := originKleinPole_norm M
  have hV : ‖V‖ = 1 := originKleinPole_norm N
  have hU₀ : U.re ^ 2 + U.im ^ 2 = 1 := by
    rw [pow_two,pow_two,←Complex.normSq_apply, Complex.normSq_eq_norm_sq, hU, one_pow]
  have hV₀ : V.re ^ 2 + V.im ^ 2 = 1 := by
    rw [pow_two,pow_two,←Complex.normSq_apply, Complex.normSq_eq_norm_sq, hV, one_pow]
  have hChord : ‖U - V‖^2 = 2 * (1 - (U * star V).re) := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    nlinarith only [hU₀,hV₀]
  have hRow (A : SL(2, ℝ)) (hA : originKleinDecoration A = d) :
      (A 1 0)^2 + (A 1 1)^2 = 2 / d := by
    have hD : (A 1 0)^2 + (A 1 1)^2 ≠ 0 := by
      intro he
      simp only [originKleinDecoration,he,div_zero] at hA
      exact hd.ne' hA.symm
    change 2 / ((A 1 0)^2 + (A 1 1)^2) = d at hA
    exact (eq_div_iff hd.ne').mpr (by rw [mul_comm]; exact ((div_eq_iff hD).mp hA).symm)
  have hPair : 1 - (U * star V).re = 2 * c^2 / ((2/d)*(2/d)) := by
    rw [show U = originKleinPole M from rfl,show V = originKleinPole N from rfl,
      actual_origin_ideal_pole_pairing,hRow M hM,hRow N hN]
  change |c| = ‖U-V‖/d
  apply (sq_eq_sq₀ (abs_nonneg c) (div_nonneg (norm_nonneg _) hd.le)).mp
  rw [sq_abs,div_pow,hChord,hPair]
  field_simp [hd.ne']

/-- In the normalized positive face, a true counterclockwise angle gap reads
as its positive sine half-angle with the original common decoration. -/
theorem actual_origin_physical_lambda_eq_normalized_angle_gap (M N : SL(2, ℝ))
    (d a b : ℝ) (hd : 0 < d) (hD : originKleinDecoration M = d)
    (hD' : originKleinDecoration N = d) (ha : originKleinPole M = Complex.exp (Complex.I * a))
    (hb : originKleinPole N = Complex.exp (Complex.I * b))
    (hab : a < b) (hGap : b - a < 2 * Real.pi) :
    actualOriginPhysicalLambda M N = 2 * Real.sin ((b-a)/2) / d := by
  rw [actual_origin_physical_lambda_eq_normalized_chord M N d hd hD hD',ha,hb,
    ←norm_neg,neg_sub]
  have hExp : Complex.exp (Complex.I * b) - Complex.exp (Complex.I * a) =
      Complex.exp (Complex.I * a) * (Complex.exp (Complex.I * ((b-a : ℝ) : ℂ)) - 1) := by
    rw [mul_sub,mul_one,←Complex.exp_add]
    push_cast
    congr 2
    ring
  rw [hExp,norm_mul,show ‖Complex.exp (Complex.I * a)‖ = 1 by
    rw [mul_comm,Complex.norm_exp_ofReal_mul_I],one_mul,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [Real.norm_eq_abs,abs_of_pos]
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hab])
    (by linarith only [hGap]))

/-- The original logarithmic shear formula uses the four lower-row determinants
of the physical quadrilateral, with no choice of independent row scales. -/
def actualOriginPhysicalShear (A B C D : SL(2, ℝ)) : ℝ :=
  Real.log (actualOriginPhysicalLambda A C * actualOriginPhysicalLambda B D /
    (actualOriginPhysicalLambda B C * actualOriginPhysicalLambda A D))

/-- The exact logarithmic shear is invariant under a common actual deck frame. -/
theorem actual_origin_physical_shear_right_frame (A B C D Q : SL(2, ℝ)) :
    actualOriginPhysicalShear (A*Q) (B*Q) (C*Q) (D*Q) = actualOriginPhysicalShear A B C D := by
  simp only [actualOriginPhysicalShear,actual_origin_physical_lambda_right_frame]

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- Moving an actual positive center to the reference point gives equal
physical decorations for every pair of its original nearest contacts. -/
theorem actual_origin_normalized_nearest_decorations_eq (P Q : SL(2, ℝ)) (z : ℍ)
    (hQ : Q • UpperHalfPlane.I = z) (a b : Γ)
    (ha : ActualOriginNearest Γ P z a) (hb : ActualOriginNearest Γ P z b) :
    originKleinDecoration (P⁻¹ * ((a⁻¹ : Γ) : SL(2, ℝ)) * Q) =
      originKleinDecoration (P⁻¹ * ((b⁻¹ : Γ) : SL(2, ℝ)) * Q) := by
  have he := (ha b).antisymm (hb a)
  simp only [originKleinDecoration_eq_twice_height_at_I,mul_smul,hQ]
  exact congrArg (fun t : ℝ => 2*t) (inv_injective (by simpa only [one_div,mul_smul] using he))

/-- In a retained cusp frame, the actual edge between two original null
contacts is their horizontal separation times the forced common square. -/
theorem actual_origin_null_contact_physical_lambda (P Q : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r a b : ℝ) (hr : 0 < r) (hab : a < b)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r) :
    let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
    let D := 2 / (r * originKleinDecoration Q⁻¹)
    ∃ g h : Γ, a = -((M g * Q) 1 1 / (M g * Q) 1 0) ∧
      b = -((M h * Q) 1 1 / (M h * Q) 1 0) ∧
      actualOriginPhysicalLambda (M g) (M h) = D * (b-a) ∧
      actualOriginPhysicalLambda (M g) Q⁻¹ = Real.sqrt D ∧
      actualOriginPhysicalLambda (M h) Q⁻¹ = Real.sqrt D := by
  intro M D
  obtain ⟨g,hg,ha⟩ := ha
  obtain ⟨h,hh,hb⟩ := hb
  let A := M g * Q
  let B := M h * Q
  let u := A 1 0
  let v := B 1 0
  have hD : 0 < r * originKleinDecoration Q⁻¹ := mul_pos hr (originKleinDecoration_pos _)
  have hD₀ : 0 < D := div_pos (by norm_num) hD
  have hu : u^2 = D := (eq_div_iff hD.ne').mpr (by
    rw [mul_comm]
    exact ((actual_origin_null_support_site_relation Γ P Q p hp hP r g).2.mp hg).symm)
  have hv : v^2 = D := (eq_div_iff hD.ne').mpr (by
    rw [mul_comm]
    exact ((actual_origin_null_support_site_relation Γ P Q p hp hP r h).2.mp hh).symm)
  have hU : u ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hu; exact hD₀.ne' hu.symm
  have hV : v ≠ 0 := by intro h; rw [h,zero_pow (by decide)] at hv; exact hD₀.ne' hv.symm
  have hAu : A 1 1 = -a*u := by
    change a = -(A 1 1 / u) at ha
    rw [eq_neg_iff_add_eq_zero] at ha
    have he := congrArg (fun x : ℝ => x*u) ha
    simp only [add_mul,div_mul_cancel₀ _ hU,zero_mul] at he
    linarith only [he]
  have hBv : B 1 1 = -b*v := by
    change b = -(B 1 1 / v) at hb
    rw [eq_neg_iff_add_eq_zero] at hb
    have he := congrArg (fun x : ℝ => x*v) hb
    simp only [add_mul,div_mul_cancel₀ _ hV,zero_mul] at he
    linarith only [he]
  have huS : |u| = Real.sqrt D := by rw [←hu,Real.sqrt_sq_eq_abs]
  have hvS : |v| = Real.sqrt D := by rw [←hv,Real.sqrt_sq_eq_abs]
  have hPole (R : SL(2, ℝ)) : actualOriginPhysicalLambda R Q⁻¹ = |(R*Q) 1 0| := by
    rw [←actual_origin_physical_lambda_right_frame R Q⁻¹ Q,inv_mul_cancel]
    norm_num [actualOriginPhysicalLambda,Matrix.SpecialLinearGroup.coe_one]
  refine ⟨g,h,ha,hb,?_,(hPole _).trans huS,(hPole _).trans hvS⟩
  rw [←actual_origin_physical_lambda_right_frame (M g) (M h) Q]
  change |u * B 1 1 - A 1 1 * v| = D * (b-a)
  rw [hAu,hBv,show u * (-b*v) - (-a*u)*v = (u*v)*(a-b) by ring,
    abs_mul,abs_mul,huS,hvS,abs_of_nonpos (sub_nonpos.mpr hab.le),
    Real.mul_self_sqrt hD₀.le,neg_sub]

end WP.V5.Brownian.BC
