import Papers.WP.Proof.Geometry.CompactConvexPhysicalBoundaryAngles
import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture

/-! The original physical geodesic becomes the unit circle in the true
cyclic cover, with the original convex domain on its closed outer side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet

private def physical_flip_real : ℝ ≃ₜ ℝ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

/-- The actual Fermi axis forms the whole unit circle of an oriented
complete cyclic polar chart. Convexity gives the required global side
inequality and strictness on the actual original interior. -/
theorem actual_physical_axis_polar_support (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (C : Set ℍ) (hC : GeodesicallyConvex C)
    (o : ℍ) (ho : o ∈ interior C) (hAxis : range (hyperbolicAxis A hA) ⊆ frontier C) :
    let q := OrbitSurface.projection (Subgroup.zpowers A)
    ∃ E : OrbitSurface (Subgroup.zpowers A) ≃ₜ {z : ℂ // z ≠ 0},
      E '' (q '' range (hyperbolicAxis A hA)) = {p | ‖p.val‖ = 1} ∧
      (∀ z ∈ C, 1 ≤ ‖(E (q z)).val‖) ∧
      ∀ z ∈ interior C, 1 < ‖(E (q z)).val‖ := by
  dsimp only
  let q := OrbitSurface.projection (Subgroup.zpowers A)
  let P := conjugator A hA
  let L := translationLength A
  let f := boundaryAxisAffine P
  let u (z : ℍ) := (P⁻¹ • z).re / (P⁻¹ • z).im
  let B : ℝ ≃ₜ ℝ := if f (klein o) < 0 then physical_flip_real else Homeomorph.refl ℝ
  let Q := quotientHomeomorph A hA
  let E := Q.trans ((B.prodCongr (Homeomorph.refl (AddCircle L))).trans
    (cylinderPuncture L (translationLength_pos A hA).ne'))
  have hNorm (z : ℍ) : ‖(E (q z)).val‖ = Real.exp (B (u z)) := by
    change ‖Real.exp (B (Q (q z)).1) •
      (AddCircle.homeomorphCircle (translationLength_pos A hA).ne' (Q (q z)).2 : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Circle.norm_coe,mul_one]
    rfl
  have hPosFactor (z : ℍ) : ∃ k > (0 : ℝ), f (klein z) = k * u z := by
    change ∃ k > (0 : ℝ), boundaryAxisAffine P (klein z) = _
    rw [boundaryAxisAffine_numerator,kleinActionNumer_klein,Complex.smul_re,smul_eq_mul]
    let w := P⁻¹ • z
    let k := (2 * mobiusEnergy (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) z / kleinDenom z) *
      (2 * w.im / kleinDenom w)
    have hk : 0 < k := mul_pos (div_pos (mul_pos (by norm_num) (mobiusEnergy_pos _ _)) (kleinDenom_pos _))
      (div_pos (mul_pos (by norm_num) w.im_pos) (kleinDenom_pos _))
    refine ⟨k,hk,?_⟩
    change (2 * mobiusEnergy (Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) z / kleinDenom z) *
      (2 * w.re / kleinDenom w) = k * (w.re / w.im)
    dsimp only [k]
    field_simp [w.im_pos.ne', (kleinDenom_pos z).ne', (kleinDenom_pos w).ne']
    <;> ring
  have hWeak (z : ℍ) (hz : z ∈ C) : 0 ≤ B (u z) := by
    have hSide := (boundaryAffine_domain_support C o hC ho P hAxis).2 _ (mem_image_of_mem klein hz)
    obtain ⟨k,hk,hEq⟩ := hPosFactor z
    by_cases hn : f (klein o) < 0
    · change centerOrientedAffine f (klein o) (klein z) ≤ 0 at hSide
      rw [centerOrientedAffine,ite_eq_left hn,hEq] at hSide
      change 0 ≤ (if f (klein o) < 0 then physical_flip_real else Homeomorph.refl ℝ) (u z)
      rw [ite_eq_left hn]
      exact neg_nonneg.mpr (nonpos_of_mul_nonpos_right hSide hk)
    · change centerOrientedAffine f (klein o) (klein z) ≤ 0 at hSide
      rw [centerOrientedAffine,ite_eq_right hn] at hSide
      change -(f (klein z)) ≤ 0 at hSide
      rw [hEq] at hSide
      change 0 ≤ (if f (klein o) < 0 then physical_flip_real else Homeomorph.refl ℝ) (u z)
      rw [ite_eq_right hn]
      exact nonneg_of_mul_nonneg_right (neg_nonpos.mp hSide) hk
  have hZero (z : ℍ) : ‖(E (q z)).val‖ = 1 ↔ z ∈ range (hyperbolicAxis A hA) := by
    rw [hNorm,← Real.exp_zero]
    change Real.exp (B (u z)) = Real.exp 0 ↔ _
    rw [Real.exp_injective.eq_iff]
    have hB₀ : B 0 = 0 := by
      change (if f (klein o) < 0 then physical_flip_real else Homeomorph.refl ℝ) 0 = 0
      split_ifs <;> simp [physical_flip_real]
    nth_rw 1 [←hB₀]
    rw [B.injective.eq_iff]
    obtain ⟨k,hk,hEq⟩ := hPosFactor z
    change u z = 0 ↔ z ∈ range (conjugateAxis P)
    rw [←boundaryAxisAffine_zero_iff,hEq,mul_eq_zero,or_iff_right hk.ne']
  refine ⟨E,?_,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact (hZero z).mpr hz
    · intro hp
      obtain ⟨a,rfl⟩ := E.surjective p
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) a
      exact ⟨q z,⟨z,(hZero z).mp hp,rfl⟩,rfl⟩
  · intro z hz
    rw [hNorm,←Real.exp_zero]
    exact Real.exp_le_exp.mpr (hWeak z hz)
  · intro z hz
    have hw : 1 ≤ ‖(E (q z)).val‖ := by
      rw [hNorm,←Real.exp_zero]
      exact Real.exp_le_exp.mpr (hWeak z (interior_subset hz))
    apply hw.lt_of_ne
    intro h
    exact (hAxis ((hZero z).mp h.symm)).2 hz

end WP.V5.Stage1.SupportRelativeCandidate
