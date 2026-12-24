import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.SignedConjugacyUnfolding

/-! Exact pushforward of a cutout from a complete elementary model into
its embedded physical end. The model complement is integrated before
any infinite uncut term is subtracted. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory WP.V5.Local.CosetUnfolding
open WP.Geometry.HyperbolicModel WP.V5.Spectral.ActualTraceDeterministic
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Spectral.SchulzeExact

variable {Γ : Subgroup SL(2, ℝ)} (H : Subgroup Γ)

/-- Sum a function on the complete cyclic model over the actual left
cosets of its deck group. -/
def actualCyclicScalarPeriodization (F : ℍ → ℝ) (z : ℍ) : ℝ :=
  ∑' q : Γ ⧸ H, F (q.out⁻¹ • z)

private theorem actual_cyclic_cutoff_support_unique [IsCancelSMul Γ ℍ]
    (V : Set ℍ) (hV : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → ∃ h : H, h • x = y)
    (x z : ℍ) (hx : x ∈ V) (g : Γ) (hg : g • x = z)
    (q : Γ ⧸ H) (hq : q.out⁻¹ • z ∈ V) :
    q = QuotientGroup.mk g := by
  have hSame : OrbitSurface.projection Γ x =
      OrbitSurface.projection Γ (q.out⁻¹ • z) := by
    rw [OrbitSurface.projection_smul, ← hg, OrbitSurface.projection_smul]
  obtain ⟨h,hh⟩ := hV x hx _ hq hSame
  have hG : q.out * (h : Γ) = g := by
    apply IsCancelSMul.right_cancel _ _ x
    rw [mul_smul, show (h : Γ) • x = q.out⁻¹ • z from hh, smul_inv_smul, hg]
  have hOut : (QuotientGroup.mk q.out : Γ ⧸ H) = QuotientGroup.mk g := by
    apply QuotientGroup.eq.mpr
    rw [← hG, ← mul_assoc, inv_mul_cancel, one_mul]
    exact h.property
  exact (QuotientGroup.out_eq' q).symm.trans hOut

/-- The physical cutout in an injective actual end has exactly one
contributing coset. Its value agrees with the complete model on that
end and vanishes at original points outside the end image. -/
theorem actual_embedded_cyclic_cutout_readout [IsCancelSMul Γ ℍ]
    (V : Set ℍ) (hV : ∀ x ∈ V, ∀ y ∈ V,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → ∃ h : H, h • x = y)
    (χ F : ℍ → ℝ) (hOff : ∀ x ∉ V, χ x = 0)
    (hχ : ∀ h : H, ∀ x, χ (h • x) = χ x) (hF : ∀ h : H, ∀ x, F (h • x) = F x)
    (z : ℍ) :
    let R := actualCyclicScalarPeriodization H (fun y => χ y ^ 2 * F y) z
    (∀ x ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ z →
      R = χ x ^ 2 * F x) ∧
    (OrbitSurface.projection Γ z ∉ OrbitSurface.projection Γ '' V → R = 0) := by
  intro R
  constructor
  · intro x hx hxz
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ x z).mp hxz
    let q₀ : Γ ⧸ H := QuotientGroup.mk g
    have hq₀ : q₀.out⁻¹ * g ∈ H := QuotientGroup.eq.mp (QuotientGroup.out_eq' q₀)
    let b : H := ⟨q₀.out⁻¹ * g,hq₀⟩
    have hY : q₀.out⁻¹ • z = b • x := by
      rw [← hg,← mul_smul]
      rfl
    change (∑' q : Γ ⧸ H, χ (q.out⁻¹ • z)^2 * F (q.out⁻¹ • z)) = _
    rw [tsum_eq_single q₀, hY, hχ, hF]
    intro q hq
    have hVq : q.out⁻¹ • z ∉ V := fun h =>
      hq (actual_cyclic_cutoff_support_unique H V hV x z hx g hg q h)
    rw [hOff _ hVq, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
  · intro hz
    have hZero (q : Γ ⧸ H) : χ (q.out⁻¹ • z)^2 * F (q.out⁻¹ • z) = 0 := by
      have hq : q.out⁻¹ • z ∉ V := fun h =>
        hz ⟨q.out⁻¹ • z,h,OrbitSurface.projection_smul Γ q.out⁻¹ z⟩
      rw [hOff _ hq, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
    change (∑' q : Γ ⧸ H, χ (q.out⁻¹ • z)^2 * F (q.out⁻¹ • z)) = 0
    simp only [hZero,tsum_zero]

/-- After the local end piece is cut out of the complete physical
model, the remaining original diagonal is the coset sum of its
integrable model complement, with the same signed measure. -/
theorem actual_cyclic_complete_minus_cutout_integral
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (χ F : ℍ → ℝ)
    (hχ : Measurable χ) (hF : Measurable F) (hBound : ∀ x, ‖χ x‖ ≤ 1)
    (hχInv : ∀ h : H, ∀ x, χ (h • x) = χ x) (hFInv : ∀ h : H, ∀ x, F (h • x) = F x)
    (hAbs : ∀ z, Summable (fun q : Γ ⧸ H => ‖F (q.out⁻¹ • z)‖))
    (t : Set ℍ) (ht : IsFundamentalDomain H t volume)
    (hInt : IntegrableOn (fun x => (1 - χ x^2) * F x) t) :
    let K (z : ℍ) := actualCyclicScalarPeriodization H F z -
      actualCyclicScalarPeriodization H (fun y => χ y ^ 2 * F y) z
    IntegrableOn K (OrbitSurface.fundamentalDomain Γ) ∧
      (∫ z in OrbitSurface.fundamentalDomain Γ, K z) = ∫ x in t, (1 - χ x^2) * F x := by
  intro K
  let M (x : ℍ) := (1 - χ x^2) * F x
  have hM : Measurable M := (measurable_const.sub (hχ.pow_const 2)).mul hF
  have hInv (h : H) (x : ℍ) : M (h • x) = M x := by simp only [M,hχInv,hFInv]
  have hK (z : ℍ) : K z = actualCyclicScalarPeriodization H M z := by
    unfold K actualCyclicScalarPeriodization
    have hCut : Summable (fun q : Γ ⧸ H => χ (q.out⁻¹ • z)^2 * F (q.out⁻¹ • z)) :=
      (hAbs z).of_norm_bounded (fun q => by
        rw [norm_mul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hBound _)))
    rw [← (hAbs z).of_norm.tsum_sub hCut]
    exact tsum_congr (fun q => by unfold M; ring)
  have h := integral_tsum_coset_unfolding H (OrbitSurface.isFundamentalDomain Γ) ht M hM hInv hInt
  rw [funext hK]
  exact h


end WP.V5.Spectral.SchulzeExact
