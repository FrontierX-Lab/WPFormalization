import Papers.WP.Proof.Spectral.CriticalScattering.LevelSixGroup
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Area
import Papers.WP.Proof.Geometry.HoroballStripArea

/-! The literal level-six quotient has finite positive hyperbolic area. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Pointwise

namespace WP.V5.Spectral.CriticalScattering

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem modular_domain_finite_area : (volume : Measure ℍ) ModularGroup.fd < ⊤ := by
  let B := unipotent (-1)
  have hSub : ModularGroup.fd ⊆ B • horoballStrip 2 (1 / 2) := by
    intro z hz
    have hRe := abs_le.mp hz.2
    have hIm := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
    have hHeight : 1 / 2 < z.im := by
      by_contra! h
      have hsq := pow_le_pow_left₀ z.im_pos.le h 2
      nlinarith only [hIm,hsq]
    refine ⟨(1 : ℝ) +ᵥ z, ⟨?_,?_⟩, ?_⟩
    · rw [UpperHalfPlane.vadd_re]
      exact ⟨by linarith [hRe.1], by linarith [hRe.2]⟩
    · rwa [UpperHalfPlane.vadd_im]
    · change unipotent (-1) • ((1 : ℝ) +ᵥ z) = z
      rw [unipotent_smul, vadd_vadd, neg_add_cancel, zero_vadd]
  apply (measure_mono hSub).trans_lt
  change (volume : Measure ℍ)
    (Matrix.SpecialLinearGroup.mapGL ℝ B • horoballStrip 2 (1 / 2)) < ⊤
  rw [measure_smul, volume_horoballStrip _ _ (by norm_num)]
  exact ENNReal.ofReal_lt_top

/-- A finite union of literal translates of the standard modular domain
meets every orbit of the actual effective level-six group. -/
private theorem levelSix_finite_area_cover :
    ∃ S : Set ℍ, (volume : Measure ℍ) S < ⊤ ∧
      ∀ z : ℍ, ∃ a : Deck levelSixSurfaceGroup, a • z ∈ S := by
  let K := CongruenceSubgroup.Gamma0 6
  let I := SL(2, ℤ) ⧸ K
  let : Fintype I := Fintype.ofFinite I
  let r : I → SL(2, ℤ) := Quotient.out
  let tile (i : I) : Set ℍ := Matrix.SpecialLinearGroup.mapGL ℝ ((r i)⁻¹) • ModularGroup.fd
  refine ⟨⋃ i, tile i, ?_, ?_⟩
  · apply (measure_iUnion_le tile).trans_lt
    rw [tsum_fintype, ENNReal.sum_lt_top]
    intro i _
    dsimp only [tile]
    rw [measure_smul]
    exact modular_domain_finite_area
  · intro z
    obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd z
    let i : I := QuotientGroup.mk g
    let a := (r i)⁻¹ * g
    have ha : a ∈ K := QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq i))
    let aR : SL(2, ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) a
    let γ : Deck levelSixSurfaceGroup := ⟨QuotientGroup.mk aR, Subgroup.mem_map.mpr ⟨a,ha,rfl⟩⟩
    refine ⟨γ, mem_iUnion.mpr ⟨i, g • z, hg, ?_⟩⟩
    change (r i)⁻¹ • (g • z) = a • z
    exact (mul_smul ((r i)⁻¹) g z).symm

/-- The original level-six example is a genuine cofinite surface group for
its physical Dirichlet area, as required by the scattering endpoint. -/
def levelSixCofiniteSurfaceGroup : CofiniteSurfaceGroup := by
  let Γ := levelSixSurfaceGroup
  let μ : Measure ℍ := volume
  let D := dirichletDomain Γ
  let : SMulInvariantMeasure (Deck Γ) ℍ μ :=
    ⟨fun a _ h => (WP.V5.RootedHolonomy.measurePreserving_psl (a : PSL2)).measure_preimage
      h.nullMeasurableSet⟩
  have hD : IsFundamentalDomain (Deck Γ) D μ := native_dirichletDomain_isFundamental Γ
  refine ⟨Γ, ?_, ?_⟩
  · rw [area_univ]
    intro hZero
    change μ D = 0 at hZero
    have hWhole := hD.measure_eq_tsum (univ : Set ℍ)
    simp only [smul_set_univ, univ_inter, hZero, tsum_zero] at hWhole
    have hUnit : μ (horoballStrip 1 1) = 1 := by
      change volume (horoballStrip 1 1) = 1
      rw [volume_horoballStrip 1 1 zero_lt_one]
      norm_num
    have hLe : μ (horoballStrip 1 1) ≤ μ univ := measure_mono (subset_univ _)
    rw [hUnit,hWhole] at hLe
    norm_num at hLe
  · rw [area_univ]
    obtain ⟨S,hS,hCover⟩ := levelSix_finite_area_cover
    have hSub : D ⊆ ⋃ a : Deck Γ, a • S ∩ D := by
      intro z hz
      obtain ⟨a,ha⟩ := hCover z
      exact mem_iUnion.mpr ⟨a⁻¹, ⟨⟨a • z, ha, inv_smul_smul a z⟩, hz⟩⟩
    change μ D ≠ ⊤
    exact ((measure_mono hSub).trans (measure_iUnion_le _)).trans_lt
      ((hD.measure_eq_tsum S).symm.trans_lt hS) |>.ne

end WP.V5.Spectral.CriticalScattering
