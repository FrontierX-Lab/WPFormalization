import Papers.WP.Proof.Geometry.MarkedParabolicPants.CompactTransportTarget
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Mathlib.Algebra.Group.Int.Units
import Mathlib.GroupTheory.FreeGroup.Reduce

/-! The prescribed physical cusp motion is rigid on every overlap in its
actual precisely invariant horoball. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.MarkedPantsFamilyProposal

open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification

private def firstExponent : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if b then 1 else 0)

private theorem firstExponent_first : firstExponent (FreeGroup.of true) = Multiplicative.ofAdd 1 := by
  rw [firstExponent,FreeGroup.lift_apply_of]
  rfl

private theorem firstGenerator_ne_one : FreeGroup.of true ≠ (1 : FreeGroup Bool) := by
  intro h
  have h1 := congrArg firstExponent h
  rw [firstExponent_first,map_one firstExponent] at h1
  exact (by norm_num : (1 : ℤ) ≠ 0) (congrArg Multiplicative.toAdd h1)

private theorem firstGenerator_not_proper_power (g : FreeGroup Bool) (n : ℕ) (hn : 2 ≤ n) :
    g ^ n ≠ FreeGroup.of true := by
  intro he
  have h := congrArg firstExponent he
  rw [map_pow,firstExponent_first] at h
  have hh : (n : ℤ) * (firstExponent g).toAdd = 1 := by
    have hh := congrArg Multiplicative.toAdd h
    change n • (firstExponent g).toAdd = 1 at hh
    simpa only [nsmul_eq_mul] using hh
  have hUnit : IsUnit (n : ℤ) := isUnit_of_dvd_one ⟨(firstExponent g).toAdd,hh.symm⟩
  rcases Int.isUnit_iff.mp hUnit with k | k <;> omega

theorem pair_representation_first (X Y : SL(2,ℝ)) :
    pairRepresentation X Y (FreeGroup.of true) = X := by
  rw [pairRepresentation,FreeGroup.lift_apply_of]
  rfl

theorem framedCompactBand_isCompact (P : SL(2,ℝ)) (a b : ℝ) :
    IsCompact (framedCompactBand P a b) :=
  (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_const_smul P).comp horizontalCoordinates.symm.continuous)

theorem framedCompactBand_subset_first_horoball {P X : SL(2,ℝ)} {a b : ℝ}
    (hX : inFrame P X = unipotent 1) (ha : cuspCutHeight 1 (1/4) < a) :
    framedCompactBand P a b ⊆ displacementRegion X (1/4) := by
  rintro _ ⟨p,hp,rfl⟩
  have hf := displacementRegion_coordinate_height P X 1 (Or.inl hX)
    (by norm_num) (1/4) (by norm_num) (P • horizontalCoordinates.symm p)
  apply hf.mpr
  change cuspCutHeight 1 (1/4) < (horizontalCoordinates (P⁻¹ • (P • horizontalCoordinates.symm p))).2
  rw [inv_smul_smul,horizontalCoordinates.apply_symm_apply]
  exact ha.trans_le hp.2.1

/-- Any actual ordered word with an overlap inside the first physical
cuspidal horoball belongs to the original first-generator subgroup. -/
theorem marked_first_horoball_word_is_power (X Y P : SL(2,ℝ))
    (hX : inFrame P X = unipotent 1)
    (hi : Function.Injective (pairRepresentation X Y))
    [DiscreteTopology (pairRepresentation X Y).range]
    [IsCancelSMul (pairRepresentation X Y).range ℍ]
    (g : FreeGroup Bool) (z : ℍ)
    (hz : z ∈ displacementRegion X (1/4))
    (hg : pairRepresentation X Y g • z ∈ displacementRegion X (1/4)) :
    ∃ n : ℤ, g = (FreeGroup.of true) ^ n := by
  let ρ := pairRepresentation X Y
  let a : ρ.range := ⟨ρ g,⟨g,rfl⟩⟩
  let d : ρ.range := ⟨X,⟨FreeGroup.of true,pair_representation_first X Y⟩⟩
  have hdx : (d : SL(2,ℝ)) = ρ (FreeGroup.of true) := (pair_representation_first X Y).symm
  have hne : d ≠ 1 := by
    intro he
    apply firstGenerator_ne_one
    apply hi
    rw [← hdx,map_one]
    exact congrArg Subtype.val he
  have hTr : |Matrix.trace (d : SL(2,ℝ)).val| = 2 := by
    have ht := trace_conjugate X P⁻¹
    rw [inv_inv] at ht
    change Matrix.trace (inFrame P X).val = Matrix.trace X.val at ht
    rw [hX] at ht
    have he : Matrix.trace X.val = 2 := ht.symm.trans (by norm_num [unipotent,Matrix.trace_fin_two])
    change |Matrix.trace X.val| = 2
    rw [he]
    norm_num
  have hp (u : ρ.range) (k : ℕ) (hk : 2 ≤ k) : u^k ≠ d := by
    obtain ⟨w,hw⟩ := u.property
    intro he
    apply firstGenerator_not_proper_power w k hk
    apply hi
    rw [map_pow,hw,← hdx]
    exact congrArg Subtype.val he
  obtain ⟨n,hn⟩ := parabolic_identification_is_power ρ.range d hne hTr hp
    (1/4) (by norm_num) a z hz hg
  refine ⟨n,hi ?_⟩
  rw [map_zpow,← hdx]
  exact congrArg Subtype.val hn

/-- The prescribed moving first-cusp frame intertwines every actual word
that can meet the base physical cusp chart. -/
theorem first_cusp_motion_intertwines_overlap (X₀ Y₀ P₀ X Y P : SL(2,ℝ))
    (hX₀ : inFrame P₀ X₀ = unipotent 1) (hX : inFrame P X = unipotent 1)
    (hi : Function.Injective (pairRepresentation X₀ Y₀))
    [DiscreteTopology (pairRepresentation X₀ Y₀).range]
    [IsCancelSMul (pairRepresentation X₀ Y₀).range ℍ]
    (g : FreeGroup Bool) (z : ℍ)
    (hz : z ∈ displacementRegion X₀ (1/4))
    (hg : pairRepresentation X₀ Y₀ g • z ∈ displacementRegion X₀ (1/4)) :
    pairRepresentation X Y g • ((P * P₀⁻¹) • z) =
      (P * P₀⁻¹) • (pairRepresentation X₀ Y₀ g • z) := by
  obtain ⟨n,hn⟩ := marked_first_horoball_word_is_power X₀ Y₀ P₀ hX₀ hi g z hz hg
  let C := P * P₀⁻¹
  have hCX : C * X₀ * C⁻¹ = X := by
    calc
      C * X₀ * C⁻¹ = P * (inFrame P₀ X₀) * P⁻¹ := by dsimp [C,inFrame]; group
      _ = P * (inFrame P X) * P⁻¹ := by rw [hX₀,hX]
      _ = X := by unfold inFrame; group
  have hPower : X ^ n = C * X₀ ^ n * C⁻¹ := by
    change X ^ n = MulAut.conj C (X₀ ^ n)
    rw [map_zpow]
    exact congrArg (fun a : SL(2,ℝ) => a^n) hCX.symm
  rw [hn,map_zpow,map_zpow,pair_representation_first,pair_representation_first,hPower]
  change (C * X₀^n * C⁻¹) • (C • z) = C • (X₀^n • z)
  simp only [mul_smul,inv_smul_smul]

#print axioms first_cusp_motion_intertwines_overlap
#print axioms framedCompactBand_subset_first_horoball

end WP.V5.Stage1.MarkedPantsFamilyProposal
