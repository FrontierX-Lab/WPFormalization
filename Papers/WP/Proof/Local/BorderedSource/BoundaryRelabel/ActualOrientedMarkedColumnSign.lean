import Papers.WP.Proof.Local.GenuineCutModuli.MarkedWallRaySlope
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMobiusProjectionGerm
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Local.BorderedWP.Representations

/-! The original oriented marking fixes the sign of the first-column
product of any actual word viewed from the common expanding axial word. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (psl_smul_isotopicToIdentity)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_add diagonal_val)
open WP.Geometry.HyperbolicBoundary (normalized_marking_ray_column_sign)
open WP.V5.RootedHolonomy.PositiveFrame

private theorem diagonal_nat_zero : diagonal 0 = 1 := by
  apply Subtype.ext
  rw [diagonal_val]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem orientation_preserving_framed_column_product
    (G : ℍ ≃ₜ ℍ) (hIso : IsotopicToIdentity G)
    (L K : ℝ) (hL : 0 < L) (hK : 0 < K)
    (M N : SL(2, ℝ))
    (hA : ∀ z : ℍ, G (diagonal L • z) = diagonal K • G z)
    (hB : ∀ z : ℍ, G (M • z) = N • G z)
    (hM : M 0 0 * M 1 0 ≠ 0) :
    0 < (M 0 0 * M 1 0) * (N 0 0 * N 1 0) := by
  let x := axis 0
  have hIter (n : ℕ) :
      G (diagonal ((n : ℝ)*L) • x) = diagonal ((n : ℝ)*K) • G x := by
    induction n with
    | zero => simp only [Nat.cast_zero,zero_mul,diagonal_nat_zero,one_smul]
    | succ n ih =>
      rw [show ((n+1 : ℕ) : ℝ)*L = L+(n : ℝ)*L by push_cast; ring,
        show ((n+1 : ℕ) : ℝ)*K = K+(n : ℝ)*K by push_cast; ring,
        diagonal_add L ((n : ℝ)*L),diagonal_add K ((n : ℝ)*K),mul_smul,mul_smul,hA,ih]
  have hN : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hCoeff := normalized_marking_ray_column_sign G hIso L K hL hK.ne'
    (by simpa only [diagonal_smul] using hA) M N x (G x)
    (fun n : ℕ => (n : ℝ)*L) (fun n : ℕ => (n : ℝ)*K)
    (hN.atTop_mul_const hL) (hN.atTop_mul_const hK) (fun n => by
      simpa only [diagonal_smul] using (hB _).trans (congrArg (N • ·) (hIter n))) hM
  rw [mul_assoc] at hCoeff
  exact (mul_pos_iff.mp hCoeff).resolve_right (fun h => hK.not_gt h.1) |>.2

/-- The common hyperbolic anchor and the actual equivariant orientation
determine the framed first-column sign on every transverse word. -/
theorem original_oriented_marked_matching_column_sign
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L₀ L₁ : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P₀ L₀)
    (sigma : BorderedWP.MarkedRepresentation P₀ L₁)
    (a b : Deck R.val) (P Q M N : SL(2, ℝ)) (L K : ℝ) (hL : 0 < L) (hK : 0 < K)
    (hA₀ : rho.val.hom a = physicalAxisTranslation P L)
    (hA₁ : sigma.val.hom a = physicalAxisTranslation Q K)
    (hB₀ : rho.val.hom b = projectInFrame P M)
    (hB₁ : sigma.val.hom b = projectInFrame Q N)
    (hM : M 0 0 * M 1 0 ≠ 0) :
    0 < (M 0 0 * M 1 0) * (N 0 0 * N 1 0) := by
  obtain ⟨F,hFI,hF⟩ := rho.property.marking
  obtain ⟨H,hHI,hH⟩ := sigma.property.marking
  let E₀ := F.symm.trans H
  have hE₀ : IsotopicToIdentity E₀ :=
    plane_isotopicToIdentity_composition (plane_isotopicToIdentity_symm hFI) hHI
  have hEquiv (d : Deck R.val) (z : ℍ) :
      E₀ (rho.val.hom d • z) = sigma.val.hom d • E₀ z := by
    obtain ⟨w,rfl⟩ := F.surjective z
    change H (F.symm (rho.val.hom d • F w)) = sigma.val.hom d • H (F.symm (F w))
    rw [←hF,F.symm_apply_apply,F.symm_apply_apply,hH]
  let G := (Homeomorph.smul (project P)).trans (E₀.trans (Homeomorph.smul (project Q⁻¹)))
  have hG : IsotopicToIdentity G :=
    plane_isotopicToIdentity_composition (psl_smul_isotopicToIdentity _)
      (plane_isotopicToIdentity_composition hE₀ (psl_smul_isotopicToIdentity _))
  have hGAction (U V : SL(2, ℝ)) (d : Deck R.val)
      (h0 : rho.val.hom d = projectInFrame P U)
      (h1 : sigma.val.hom d = projectInFrame Q V) (z : ℍ) :
      G (U • z) = V • G z := by
    have h := hEquiv d (P • z)
    rw [h0,h1] at h
    change E₀ ((P*U*P⁻¹) • (P • z)) =
      (Q*V*Q⁻¹) • E₀ (P • z) at h
    simp only [mul_smul,inv_smul_smul] at h
    change Q⁻¹ • E₀ (P • (U • z)) = V • (Q⁻¹ • E₀ (P • z))
    rw [h,inv_smul_smul]
  exact orientation_preserving_framed_column_product G hG L K hL hK M N
    (hGAction (diagonal L) (diagonal K) a hA₀ hA₁) (hGAction M N b hB₀ hB₁) hM

end WP.V5.BoundaryRelabelProposal
