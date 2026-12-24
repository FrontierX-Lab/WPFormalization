import Papers.WP.Proof.Geometry.ShortPrimitiveAxis

/-! Small-displacement injectivity for primitive waist rectangles in the physical plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open scoped UpperHalfPlane MatrixGroups
open Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis PrimitiveRoots PrimitiveAxisBridge
open WP.Geometry.HyperbolicThin

local notation "SL₂" => SL(2, ℝ)

def waistSeed (u : ℝ) : ℍ := u +ᵥ UpperHalfPlane.I

def waistLift (p : ℝ × ℝ) := diagonal p.2 • waistSeed p.1

def waistRectangle (L : ℝ) := Icc (-(1/16) : ℝ) (1/16) ×ˢ Ico (0 : ℝ) L

theorem waist_seed_im (u : ℝ) : (waistSeed u).im = 1 := by
  rw [waistSeed,UpperHalfPlane.vadd_im,UpperHalfPlane.I_im]

theorem waist_seed_re (u : ℝ) : (waistSeed u).re = u := by
  rw [waistSeed,UpperHalfPlane.vadd_re,UpperHalfPlane.I_re]
  simp

theorem waist_seed_near (u : ℝ) : dist (waistSeed u) UpperHalfPlane.I ≤ |u| := by
  rw [UpperHalfPlane.dist_eq,waist_seed_im,UpperHalfPlane.I_im,waistSeed,
    UpperHalfPlane.coe_vadd,dist_eq_norm,add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs]
  simp only [mul_one,Real.sqrt_one]
  have h := Real.sinh_le_sinh.mp ((Real.sinh_arsinh (|u| / 2)).le.trans
    (Real.self_le_sinh_iff.mpr (by positivity)))
  linarith

theorem waist_displacement (z : ℍ) (L : ℝ) (hL : 0 < L) (hu : L < 1 / 4)
    (hz : dist z UpperHalfPlane.I ≤ 1 / 16) (r : ℝ) :
    dist (diagonal r • z) (diagonal L • diagonal r • z) < 1 / 2 := by
  have he : UpperHalfPlane.I = axis 0 := by
    apply UpperHalfPlane.ext_re_im <;> simp
  have h₁ : dist (diagonal r • z) (axis r) ≤ 1 / 16 := by
    rw [he] at hz
    simpa only [diagonal_axis,zero_add] using
      ((isometry_smul ℍ (diagonal r)).dist_eq z (axis 0)).le.trans hz
  have h₂ := (isometry_smul ℍ (diagonal L)).dist_eq (axis r) (diagonal r • z)
  rw [dist_comm (axis r) (diagonal r • z)] at h₂
  have h₃ := diagonal_axis_displacement L r
  rw [abs_of_pos hL] at h₃
  exact (dist_triangle _ (axis r) _).trans_lt
    ((add_le_add le_rfl (dist_triangle _ (diagonal L • axis r) _)).trans_lt (by linarith))

theorem waist_shift (L r : ℝ) (z : ℍ) :
    diagonal L • diagonal r • z = diagonal (r + L) • z := by
  apply UpperHalfPlane.ext_re_im
  · simp only [diagonal_smul,UpperHalfPlane.pos_real_re,Real.exp_add]
    ring
  · simp only [diagonal_smul_im,Real.exp_add]
    ring

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (γ : Γ) (A : SL(2, ℝ)) {L : ℝ}

theorem waist_rectangle_injective (hL : 0 < L) (hu : L < 1 / 4)
    (hp : ∀ c : Γ, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ γ)
    (ht : ∀ z : ℍ, (γ : SL₂) • (A • z) = A • diagonal L • z)
    {p q : ℝ × ℝ} (h₁ : p ∈ waistRectangle L) (h₂ : q ∈ waistRectangle L)
    (b : Γ) (hb : (b : SL₂) • (A • waistLift p) = A • waistLift q) : p = q := by
  have h₀ : 2 < |Matrix.trace (γ : SL₂).val| := by
    apply hyperbolic_of_positive_axis γ (conjugateAxis A) (isometry_conjugateAxis A) L hL
    intro r
    rw [conjugateAxis, ht, diagonal_axis]
    rfl
  have hd (t : ℝ × ℝ) (h : t ∈ waistRectangle L) :
      dist (A • waistLift t) ((γ : SL₂) • A • waistLift t) < 1 / 2 := by
    rw [ht,(isometry_smul ℍ A).dist_eq]
    exact waist_displacement _ L hL hu
      ((waist_seed_near _).trans (abs_le.mpr h.1)) _
  have hs : dist (A • waistLift q) (((b*γ*b⁻¹ : Γ) : SL₂) • A • waistLift q) < 1/2 := by
    rw [← hb]
    change dist ((b : SL₂) • (A • waistLift p))
      (((b : SL₂) * (γ : SL₂) * (b : SL₂)⁻¹) • ((b : SL₂) • (A • waistLift p))) < _
    simp only [mul_smul,inv_smul_smul,(isometry_smul ℍ (b : SL₂)).dist_eq]
    exact hd p h₁
  have hc := deck_commute_of_small_displacement Γ γ (b * γ * b⁻¹) _ (hd q h₂) hs
  have hh := commute_of_commute_conjugate_hyperbolic Γ b γ h₀ hc
  obtain ⟨m,hm⟩ := (commute_iff_zpow_of_primitive_root Γ γ γ h₀ hp 1 (by norm_num)
    (by simp) b).mp hh
  let f := fun r : ℝ => A • diagonal r • waistSeed p.1
  have htrans (r : ℝ) : (γ : SL₂) • f r = f (r + L) := by
    rw [show f r = A • diagonal r • waistSeed p.1 from rfl,ht,waist_shift]
  have he : A • waistLift q = f (p.2 + m * L) := by
    rw [← hb, hm, Subgroup.coe_zpow]
    exact zpow_smul_axis _ _ _ htrans m p.2
  have he' := (isometry_smul ℍ A).injective he
  change waistLift q = diagonal (p.2 + m * L) • waistSeed p.1 at he'
  have hq := congrArg UpperHalfPlane.im he'
  rw [waistLift,diagonal_smul_im,diagonal_smul_im,waist_seed_im,waist_seed_im,
    mul_one,mul_one,Real.exp_eq_exp] at hq
  have hml : (-1 : ℝ) < m := by
    apply (mul_lt_mul_iff_left₀ hL).mp
    linarith only [hq,h₁.2.2,h₂.2.1]
  have hmh : (m : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hL).mp
    linarith only [hq,h₂.2.2,h₁.2.1]
  have hm₀ : m = 0 := by
    have h₃ : (-1 : ℤ) < m := by exact_mod_cast hml
    have h₄ : m < 1 := by exact_mod_cast hmh
    omega
  rw [hm₀,Int.cast_zero,zero_mul,add_zero] at hq he'
  rw [waistLift,hq] at he'
  have hx := congrArg UpperHalfPlane.re ((isometry_smul ℍ (diagonal p.2)).injective he')
  rw [waist_seed_re,waist_seed_re] at hx
  exact Prod.ext hx.symm hq.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Path
