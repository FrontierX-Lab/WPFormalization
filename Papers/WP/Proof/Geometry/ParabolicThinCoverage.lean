import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set Topology

namespace WP.Geometry.HyperbolicCusps
open HyperbolicModel HyperbolicMargulis
open HyperbolicModel.Axial.AxisClassification

/-- Passing from a nontrivial positive parabolic power to its generator
can only decrease displacement at every actual point of the upper half plane. -/
theorem parabolic_displacement_le_pow (P A : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P A = unipotent q ∨ inFrame P A = -unipotent q)
    (m : ℕ) (hm : 0 < m) (z : ℍ) : dist z (A • z) ≤ dist z (A ^ m • z) := by
  obtain ⟨w,rfl⟩ := (Homeomorph.smul P : ℍ ≃ₜ ℍ).surjective z
  have hfirst : A • (P • w) = P • (q +ᵥ w) := by
    simpa using framed_parabolic_zpow P A q hform (1 : ℤ) w
  have hpower : A ^ m • (P • w) = P • (((m : ℝ) * q) +ᵥ w) := by
    simpa only [Int.cast_natCast,zpow_natCast] using
      framed_parabolic_zpow P A q hform (m : ℤ) w
  change dist (P • w) (A • (P • w)) ≤ dist (P • w) (A ^ m • (P • w))
  rw [hfirst,hpower,(isometry_smul ℍ P).dist_eq,(isometry_smul ℍ P).dist_eq,
    horizontal_displacement,horizontal_displacement]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.arsinh_le_arsinh]
  apply div_le_div_of_nonneg_right _ (mul_pos (by norm_num) w.im_pos).le
  simp only [abs_mul,show |(m : ℝ)| = (m : ℝ) from abs_of_nonneg (Nat.cast_nonneg m)]
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [abs_nonneg q]

/-- Every actual parabolic small mover is covered by the true cusp of its
constructed primitive root, including a proper power and either trace sign. -/
theorem primitive_cusp_covers_parabolic_small_mover (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγne : γ ≠ 1)
    (ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2) (e : ℝ) (z : ℍ)
    (hz : z ∈ displacementRegion γ e) :
    ∃ δ : Γ, δ ∈ primitiveParabolics Γ ∧ z ∈ displacementRegion δ e := by
  obtain ⟨P,δ,q,m,_,hm,hform,_,htrace,hprim,hroot,_⟩ :=
    exists_actual_parabolic_cusp_frame Γ γ hγne ht
  have hδne : δ ≠ 1 := by
    intro hh
    exact hγne (by simpa only [hh,one_pow] using hroot)
  refine ⟨δ,⟨hδne,htrace,hprim⟩,?_⟩
  have hd := parabolic_displacement_le_pow P δ q hform m hm z
  change dist z ((δ : SL(2, ℝ)) • z) < 2 * e
  change dist z ((γ : SL(2, ℝ)) • z) < 2 * e at hz
  rw [hroot,Subgroup.coe_pow] at hz
  exact hd.trans_lt hz

/-- The parabolic part of the original actual small-displacement locus,
using actual lifts and actual nonidentity deck matrices. -/
def parabolicThinPart (Γ : Subgroup SL(2, ℝ)) (e : ℝ) : Set (OrbitSurface Γ) :=
  {p | ∃ z : ℍ, OrbitSurface.projection Γ z = p ∧
    ∃ γ : Γ, γ ≠ 1 ∧ |Matrix.trace (γ : SL(2, ℝ)).val| = 2 ∧
      dist z ((γ : SL(2, ℝ)) • z) < 2 * e}

theorem parabolicThinPart_eq_cuspRegions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (e : ℝ) :
    parabolicThinPart Γ e = ⋃ s ∈ cuspRegions Γ e, s := by
  ext p
  constructor
  · rintro ⟨z,hzp,γ,hγne,ht,hz⟩
    obtain ⟨δ,hδ,hzd⟩ := primitive_cusp_covers_parabolic_small_mover Γ γ hγne ht e z hz
    exact Set.mem_iUnion.mpr ⟨cuspRegion Γ e δ,Set.mem_iUnion.mpr
      ⟨⟨δ,hδ,rfl⟩,⟨z,hzd,hzp⟩⟩⟩
  · intro hp
    obtain ⟨s,hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨hs,hp⟩ := Set.mem_iUnion.mp hp
    obtain ⟨γ,hγ,rfl⟩ := hs
    obtain ⟨z,hz,hzp⟩ := hp
    exact ⟨z,hzp,γ,hγ.1,hγ.2.1,hz⟩

/-- Under the normal actual finite-area premise, this is an exact finite
cover of the complete parabolic part of the original thin locus. -/
theorem parabolicThinPart_eq_finiteCuspRegions (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (e : ℝ) (he : 0 < e) (hesmall : e ≤ 1 / 4) :
    parabolicThinPart Γ e = ⋃ s ∈ finiteCuspRegions Γ hf e he hesmall, s := by
  rw [parabolicThinPart_eq_cuspRegions]
  ext p
  simp only [Set.mem_iUnion,mem_finiteCuspRegions]

end WP.Geometry.HyperbolicCusps
