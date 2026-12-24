import Papers.WP.Proof.Geometry.ParabolicPreciseInvariance
import Mathlib.Topology.Instances.AddCircle.Defs

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

/-- Horizontal position and logarithmic height on the actual upper half plane.
The horizontal paths are horocycles, without a geodesic-isometry assertion. -/
def horizontalCoordinates : ℍ ≃ₜ ℝ × ℝ where
  toFun z := (z.re, Real.log z.im)
  invFun p := ⟨⟨p.1, Real.exp p.2⟩, Real.exp_pos _⟩
  left_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [Real.exp_log z.im_pos]
  right_inv p := by simp
  continuous_toFun := UpperHalfPlane.continuous_re.prodMk
    (UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero))
  continuous_invFun := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul
        (continuous_const : Continuous (fun _ : ℝ × ℝ => Complex.I))) using 1
    funext p
    apply Complex.ext <;> simp [Complex.exp_ofReal_re]

@[simp] theorem horizontalCoordinates_vadd (q : ℝ) (z : ℍ) :
    horizontalCoordinates (q +ᵥ z) = (q + z.re, Real.log z.im) := by
  simp [horizontalCoordinates]

/-- The same coordinates in an actual real SL frame. -/
def cuspCoordinates (P : SL(2, ℝ)) : ℍ ≃ₜ ℝ × ℝ :=
  (Homeomorph.smul P⁻¹).trans horizontalCoordinates

theorem cuspCoordinates_smul (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (z : ℍ) :
    cuspCoordinates P (A • z) =
      ((cuspCoordinates P z).1 + q, (cuspCoordinates P z).2) := by
  have he : P⁻¹ • (A • z) = inFrame P A • (P⁻¹ • z) := by
    simp [inFrame, mul_smul]
  change horizontalCoordinates (P⁻¹ • (A • z)) = _
  rw [he, signed_unipotent_action _ q hform, horizontalCoordinates_vadd]
  apply Prod.ext
  · exact add_comm _ _
  · rfl

theorem cuspCoordinates_zpow (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (n : ℤ) (z : ℍ) :
    cuspCoordinates P (A ^ n • z) =
      ((cuspCoordinates P z).1 + n * q, (cuspCoordinates P z).2) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_smul, cuspCoordinates_smul P A q hform, ih]
    apply Prod.ext
    · simp only [Int.cast_add, Int.cast_one]
      ring
    · rfl
  | pred n ih =>
    have he := cuspCoordinates_smul P A q hform (A ^ (-(n : ℤ) - 1) • z)
    rw [← mul_smul, ← zpow_one_add, show 1 + (-(n : ℤ) - 1) = -(n : ℤ) by omega, ih] at he
    apply Prod.ext
    · have hx := congrArg Prod.fst he
      simp only [Int.cast_neg, Int.cast_natCast] at hx
      simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      linarith
    · exact (congrArg Prod.snd he).symm

/-- The actual quotient-circle coordinate has period the actual horizontal
shift, and the second coordinate is the actual logarithmic height. -/
def parabolicCylinderMap (P : SL(2, ℝ)) (q : ℝ) (z : ℍ) : AddCircle q × ℝ :=
  (((cuspCoordinates P z).1 : AddCircle q), (cuspCoordinates P z).2)

theorem parabolicCylinderMap_isOpenQuotientMap (P : SL(2, ℝ)) (q : ℝ) :
    IsOpenQuotientMap (parabolicCylinderMap P q) :=
  (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).comp
    (cuspCoordinates P).isOpenQuotientMap

theorem parabolicCylinderMap_eq_iff (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) (z w : ℍ) :
    parabolicCylinderMap P q z = parabolicCylinderMap P q w ↔
      ∃ n : ℤ, A ^ n • z = w := by
  constructor
  · intro h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    change (((cuspCoordinates P z).1 : ℝ) : AddCircle q) =
      ((cuspCoordinates P w).1 : ℝ) at hx
    obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
      (QuotientAddGroup.eq_iff_sub_mem.mp hx.symm)
    refine ⟨n,(cuspCoordinates P).injective ?_⟩
    rw [cuspCoordinates_zpow P A q hform]
    apply Prod.ext
    · simp only [zsmul_eq_mul] at hn
      change (cuspCoordinates P z).1 + n * q = (cuspCoordinates P w).1
      linarith
    · exact hy
  · rintro ⟨n,rfl⟩
    unfold parabolicCylinderMap
    rw [cuspCoordinates_zpow P A q hform]
    apply Prod.ext
    · apply Eq.symm
      apply QuotientAddGroup.eq_iff_sub_mem.mpr
      have he : (cuspCoordinates P z).1 + n * q - (cuspCoordinates P z).1 = n • q := by
        rw [zsmul_eq_mul]
        ring
      rw [he]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) n
    · rfl

end WP.Geometry.HyperbolicCusps
