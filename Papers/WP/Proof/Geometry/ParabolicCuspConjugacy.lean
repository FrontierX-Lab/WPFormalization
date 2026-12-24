import Papers.WP.Proof.Geometry.ActualFiniteAreaCusp

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis

/-- An actual nontrivial primitive group element can only be the first
or inverse power of another element. -/
theorem primitive_zpow_exponent {G : Type*} [Group G] (a b : G) (hbne : b ≠ 1)
    (hprim : ∀ η : G, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ b)
    (n : ℤ) (hn : b = a ^ n) : n = 1 ∨ n = -1 := by
  cases n with
  | ofNat n =>
    change b = a ^ (n : ℤ) at hn
    have hnzero : n ≠ 0 := by
      intro he
      apply hbne
      simpa only [he,Nat.cast_zero,zpow_zero] using hn
    have hnsmall : ¬ 2 ≤ n := by
      intro he
      exact hprim a n he (by simpa only [zpow_natCast] using hn.symm)
    left
    have : n = 1 := by omega
    simp [this]
  | negSucc n =>
    have hnsmall : ¬ 2 ≤ n + 1 := by
      intro he
      apply hprim a⁻¹ (n + 1) he
      simpa only [zpow_negSucc,inv_pow] using hn.symm
    right
    have : n = 0 := by omega
    simp [this]

/-- Actual primitivity is preserved by actual group conjugation. -/
theorem primitive_conjugate {G : Type*} [Group G] (a b : G)
    (hprim : ∀ η : G, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ b) :
    ∀ η : G, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ a * b * a⁻¹ := by
  intro η k hk he
  apply hprim ((MulAut.conj a).symm η) k hk
  apply (MulAut.conj a).injective
  simpa only [map_pow, MulEquiv.apply_symm_apply, MulAut.conj_apply] using he

/-- Commuting actual primitive parabolics have the same cyclic group,
with only orientation reversal left as a possible ambiguity. -/
theorem primitive_parabolic_eq_or_inv_of_commute (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (a b : Γ) (hane : a ≠ 1)
    (hat : |Matrix.trace (a : SL(2, ℝ)).val| = 2)
    (hap : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ a)
    (hbne : b ≠ 1) (hbp : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ b)
    (hc : Commute a b) : b = a ∨ b = a⁻¹ := by
  obtain ⟨n,hn⟩ := (primitive_parabolic_centralizer Γ a hane hat hap b).mp hc.symm
  rcases primitive_zpow_exponent a b hbne hbp n hn with h | h
  · exact Or.inl (by simpa only [h,zpow_one] using hn)
  · exact Or.inr (by simpa only [h,zpow_neg_one] using hn)

/-- Inversion preserves the genuine pointwise displacement sublevel set. -/
theorem displacementRegion_inv (A : SL(2, ℝ)) (e : ℝ) :
    displacementRegion A⁻¹ e = displacementRegion A e := by
  ext z
  have hd : dist z (A⁻¹ • z) = dist z (A • z) := by
    calc
      dist z (A⁻¹ • z) = dist (A • z) (A • (A⁻¹ • z)) :=
        ((isometry_smul ℍ A).dist_eq _ _).symm
      _ = dist z (A • z) := by rw [smul_inv_smul,dist_comm]
  simp only [displacementRegion, mem_ofPred_eq, hd]

/-- Conjugating by an actual deck transformation leaves the projected cusp
region unchanged on the same original orbit surface. -/
theorem projected_displacementRegion_conjugate (Γ : Subgroup SL(2, ℝ))
    (a b : Γ) (e : ℝ) :
    OrbitSurface.projection Γ '' displacementRegion ((a * b * a⁻¹ : Γ) : SL(2, ℝ)) e =
      OrbitSurface.projection Γ '' displacementRegion b e := by
  have himage : displacementRegion ((a * b * a⁻¹ : Γ) : SL(2, ℝ)) e =
      (fun z : ℍ => (a : SL(2, ℝ)) • z) '' displacementRegion b e := by
    ext z
    constructor
    · intro hz
      refine ⟨(a : SL(2, ℝ))⁻¹ • z, ?_, smul_inv_smul _ _⟩
      change dist _ _ < _
      have hd := (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq
        ((a : SL(2, ℝ))⁻¹ • z) ((b : SL(2, ℝ)) • ((a : SL(2, ℝ))⁻¹ • z))
      simp only [smul_inv_smul] at hd
      rw [← hd]
      change dist z (((a : SL(2, ℝ)) * (b : SL(2, ℝ)) *
        (a : SL(2, ℝ))⁻¹) • z) < 2 * e at hz
      simpa only [mul_smul] using hz
    · rintro ⟨w,hw,rfl⟩
      change dist ((a : SL(2, ℝ)) • w)
        (((a : SL(2, ℝ)) * (b : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹) •
          ((a : SL(2, ℝ)) • w)) < _
      simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
      exact hw
  rw [himage,Set.image_image]
  congr 1
  funext z
  exact OrbitSurface.projection_smul Γ a z

end WP.Geometry.HyperbolicCusps
