import Papers.WP.Proof.Geometry.ParabolicSelfNormalizer
import Papers.WP.Proof.Geometry.ParabolicHoroball

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Metric Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

/-- The actual displacement sublevel set, on the original upper half plane.
For a parabolic element this will be a genuine horoball in its actual frame. -/
def displacementRegion (A : SL(2, ℝ)) (e : ℝ) : Set ℍ :=
  {z | dist z (A • z) < 2 * e}

theorem isOpen_displacementRegion (A : SL(2, ℝ)) (e : ℝ) :
    IsOpen (displacementRegion A e) := by
  apply isOpen_lt _ continuous_const
  exact continuous_id.dist (continuous_const_smul A)

theorem displacementRegion_inFrame (P A : SL(2, ℝ)) (e : ℝ) (z : ℍ) :
    P • z ∈ displacementRegion A e ↔ z ∈ displacementRegion (inFrame P A) e := by
  have he : A • (P • z) = P • (inFrame P A • z) := by
    dsimp [inFrame]
    simp only [mul_smul, smul_inv_smul]
  change dist (P • z) (A • (P • z)) < 2 * e ↔ _
  rw [he, (isometry_smul ℍ P).dist_eq]
  rfl

/-- A constructed signed parabolic frame identifies the actual displacement
set with the explicit horizontal horoball, with the exact height normalization. -/
theorem displacementRegion_horoball (P A : SL(2, ℝ)) (q e : ℝ) (he : 0 < e)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q) :
    displacementRegion A e = (fun z : ℍ => P • z) '' horoball q e := by
  ext z
  constructor
  · intro hz
    refine ⟨P⁻¹ • z, ?_, smul_inv_smul P z⟩
    apply (signed_mem_horoball_iff _ q e hform he _).mpr
    exact (displacementRegion_inFrame P A e (P⁻¹ • z)).mp (by simpa using hz)
  · rintro ⟨w, hw, rfl⟩
    exact (displacementRegion_inFrame P A e w).mpr
      ((signed_mem_horoball_iff _ q e hform he w).mp hw)

/-- Any deck identification within the small-displacement horoball of a
primitive parabolic is an actual integer power of that element. No embedding
or disjointness premise is supplied. -/
theorem parabolic_identification_is_power (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : e ≤ 1/4) (a : Γ) (z : ℍ)
    (hz : z ∈ displacementRegion γ e)
    (haz : (a : SL(2, ℝ)) • z ∈ displacementRegion γ e) :
    ∃ n : ℤ, a = γ ^ n := by
  have hz' : dist z ((γ : SL(2, ℝ)) • z) < 1/2 := by
    change dist z ((γ : SL(2, ℝ)) • z) < 2 * e at hz
    linarith
  have haz' : dist ((a : SL(2, ℝ)) • z)
      ((γ : SL(2, ℝ)) • ((a : SL(2, ℝ)) • z)) < 1/2 := by
    change dist ((a : SL(2, ℝ)) • z)
      ((γ : SL(2, ℝ)) • ((a : SL(2, ℝ)) • z)) < 2 * e at haz
    linarith
  have hconj : dist ((a : SL(2, ℝ)) • z)
      (((a * γ * a⁻¹ : Γ) : SL(2, ℝ)) • ((a : SL(2, ℝ)) • z)) < 1/2 := by
    change dist ((a : SL(2, ℝ)) • z)
      (((a : SL(2, ℝ)) * (γ : SL(2, ℝ)) * (a : SL(2, ℝ))⁻¹) •
        ((a : SL(2, ℝ)) • z)) < 1/2
    simp only [mul_smul, inv_smul_smul, (isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
    exact hz'
  have hc := deck_commute_of_small_displacement Γ γ (a * γ * a⁻¹)
    ((a : SL(2, ℝ)) • z) haz' hconj
  exact (primitive_parabolic_centralizer Γ γ hγne ht hprim a).mp
    (commute_of_commute_conjugate_parabolic Γ a γ hγne ht hc)

theorem zpow_mem_displacementRegion (A : SL(2, ℝ)) (e : ℝ) (n : ℤ) (z : ℍ) :
    A ^ n • z ∈ displacementRegion A e ↔ z ∈ displacementRegion A e := by
  have he : A • (A ^ n • z) = A ^ n • (A • z) := by
    rw [← mul_smul, ← mul_smul, (Commute.refl A).zpow_right n |>.eq]
  change dist (A ^ n • z) (A • (A ^ n • z)) < 2 * e ↔ _
  rw [he, (isometry_smul ℍ (A ^ n)).dist_eq]
  rfl

/-- Different cyclic cosets give disjoint actual open horoballs. -/
theorem parabolic_translate_disjoint (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2)
    (hprim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ γ)
    (e : ℝ) (he : e ≤ 1/4) (a : Γ) (ha : ¬ ∃ n : ℤ, a = γ ^ n) :
    Disjoint (displacementRegion γ e)
      ((fun z : ℍ => (a : SL(2, ℝ)) • z) '' displacementRegion γ e) := by
  apply Set.disjoint_left.mpr
  rintro _ hz ⟨z,hw,rfl⟩
  exact ha (parabolic_identification_is_power Γ γ hγne ht hprim e he a z hw hz)

end WP.Geometry.HyperbolicCusps
