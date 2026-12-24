import Papers.WP.Proof.Spectral.ActualCuspSubquarter.CompactPlateau
import Papers.WP.Proof.Spectral.ActualCuspExclusion.QuarterCore
import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Fixed height-one and height-two regions on the original cofinite quotient. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ContDiff ENNReal Topology

namespace WP.Geometry.HyperbolicCusps

open HyperbolicModel HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- In the exact physical cusp the transition collar is the difference of
the two open tails. -/
theorem actual_unit_cusp_collar_difference (P : SL(2, ℝ)) (γ : Γ)
    (hγ : γ ∈ primitiveParabolics Γ)
    (hFrame : inFrame P γ = unipotent 1 ∨ inFrame P γ = -unipotent 1) :
    actualUnitCuspHeightRegion Γ P (Ioi (1 : ℝ)) \
      actualUnitCuspHeightRegion Γ P (Ioi (2 : ℝ)) =
      actualUnitCuspHeightRegion Γ P (Ioc (1 : ℝ) 2) := by
  ext p
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    exact ⟨z, ⟨hz.1, ⟨hz.2, le_of_not_gt (fun h => hp ⟨z, ⟨hz.1, h⟩, rfl⟩)⟩⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, ⟨hz.1, hz.2.1⟩, rfl⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    have hw₁ : w ∈ Ico (0 : ℝ) 1 ×ˢ Ioi (1 : ℝ) :=
      ⟨hw.1, (by norm_num : (1 : ℝ) < 2).trans hw.2⟩
    have hwz := injOn_actualUnitCuspHeightProjection Γ P γ hγ hFrame hw₁
      ⟨hz.1, hz.2.1⟩ he
    exact not_lt_of_ge hz.2.2 (hwz ▸ hw.2)

/-- Distinct actual cusps have disjoint width-one tails. -/
theorem actual_height_one_tails_pairwiseDisjoint
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hg : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hF : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) :
    Pairwise (fun c d => Disjoint
      (actualUnitCuspHeightRegion Γ (P c) (Ioi (1 : ℝ)))
      (actualUnitCuspHeightRegion Γ (P d) (Ioi (1 : ℝ)))) := by
  intro c d hne
  rw [actualUnitCuspHeightRegion_Ioi Γ (P c) 1 zero_lt_one,
    actualUnitCuspHeightRegion_Ioi Γ (P d) 1 zero_lt_one]
  apply actual_distinct_unit_cusp_disjoint Γ (P c) (P d) (g c).val (g d).val
    (g c).property (g d).property (hF c) (hF d)
  intro h
  have he := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr h
  rw [hg c, hg d] at he
  exact hne he

/-- The deeper closed height-two portion lies in the same open height-one
tail of the actual surface. -/
theorem closure_actual_height_two_subset_height_one
    (g : primitiveParabolics Γ) (P : SL(2, ℝ))
    (hF : inFrame P g.val = unipotent 1 ∨ inFrame P g.val = -unipotent 1) :
    closure (actualUnitCuspHeightRegion Γ P (Ioi (2 : ℝ))) ⊆
      actualUnitCuspHeightRegion Γ P (Ioi (1 : ℝ)) := by
  rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ P g hF 2 (by norm_num),
    actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ P g hF 1 zero_lt_one,
    cuspClassRegionAt_mk, cuspClassRegionAt_mk, cuspRegion,
    closure_cuspRegion Γ g.val P 1 hF (by norm_num) _ (Real.arsinh_pos_iff.mpr (by norm_num))]
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨z, ?_, rfl⟩
  have hIneq : Real.arsinh (1 / (2 * (2 : ℝ))) < Real.arsinh (1 / (2 * (1 : ℝ))) :=
    Real.arsinh_lt_arsinh.mpr (by norm_num)
  change dist z ((g.val : SL(2, ℝ)) • z) ≤ 2 * Real.arsinh (1 / (2 * (2 : ℝ))) at hz
  change dist z ((g.val : SL(2, ℝ)) • z) < 2 * Real.arsinh (1 / (2 * (1 : ℝ)))
  linarith

/-- At both cutoffs the actual complementary core is compact, and a smooth
cutoff equal to one on the smaller core varies only in the fixed collars. -/
theorem exists_unit_cusp_subquarter_plateau
    (hFin : OrbitSurface.area Γ univ ≠ ⊤)
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hg : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hF : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) :
    let K₁ := (⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (1 : ℝ)))ᶜ
    let K₂ := (⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 : ℝ)))ᶜ
    IsCompact K₁ ∧ IsCompact K₂ ∧
    K₂ ⊆ K₁ ∪ ⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioc (1 : ℝ) 2) ∧
    ∃ χ : OrbitSurface Γ → ℝ,
      Continuous χ ∧ (∀ q, 0 ≤ χ q ∧ χ q ≤ 1) ∧ (∀ q ∈ K₁, χ q = 1) ∧
      tsupport χ ⊆ K₂ ∧
      ContDiffOn ℝ ∞ (ActualPDE.zeroExtendedLift Γ (fun q => (χ q : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet := by
  intro K₁ K₂
  let T (c : ParabolicCuspClass Γ) (a : ℝ) := actualUnitCuspHeightRegion Γ (P c) (Ioi a)
  have hK₁ : IsCompact K₁ := by
    have hEq (c : ParabolicCuspClass Γ) :
        T c 1 = cuspClassRegionAt Γ (Real.arsinh (1 / (2 * (1 : ℝ)))) c := by
      unfold T
      rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hF c) 1 zero_lt_one,
        hg c]
    change IsCompact (⋃ c, T c 1)ᶜ
    simp_rw [hEq, ← parabolicThinPart_eq_cuspClassRegions]
    exact isCompact_deepParabolicTruncation Γ hFin _ (Real.arsinh_pos_iff.mpr (by norm_num))
  have hK₂ : IsCompact K₂ :=
    isCompact_compl_actualUnitCuspHeightTwoRegions Γ hFin g P hg hF
  let O := (⋃ c, closure (T c 2))ᶜ
  let := finite_parabolicCuspClass Γ hFin
  have hO : IsOpen O :=
    (isClosed_iUnion_of_finite (fun c => isClosed_closure (s := T c 2))).isOpen_compl
  have hKO : K₁ ⊆ O := by
    intro z hz hOutside
    obtain ⟨c, hc⟩ := mem_iUnion.mp hOutside
    exact hz (mem_iUnion.mpr
      ⟨c, closure_actual_height_two_subset_height_one Γ (g c) (P c) (hF c) hc⟩)
  obtain ⟨χ, hχ, _, hSupp, h01, hOne, hSmooth⟩ :=
    ActualOperator.exists_compact_quotient_smooth_plateau Γ hK₁ hO hKO
  have hK₂Supp : tsupport χ ⊆ K₂ := by
    intro q hq hTail
    obtain ⟨c,hc⟩ := mem_iUnion.mp hTail
    exact hSupp hq (mem_iUnion.mpr ⟨c, subset_closure hc⟩)
  have hCover : K₂ ⊆ K₁ ∪ ⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioc (1 : ℝ) 2) := by
    intro q hq
    by_cases hC : q ∈ K₁
    · exact Or.inl hC
    · apply Or.inr
      have hT : q ∈ ⋃ c, T c 1 := by simpa only [K₁, mem_compl_iff, not_not] using hC
      obtain ⟨c, hc⟩ := mem_iUnion.mp hT
      have hTc : q ∉ T c 2 := fun h => hq (mem_iUnion.mpr ⟨c,h⟩)
      refine mem_iUnion.mpr ⟨c, ?_⟩
      rw [← actual_unit_cusp_collar_difference Γ (P c) (g c).val (g c).property (hF c)]
      exact ⟨hc, hTc⟩
  exact ⟨hK₁, hK₂, hCover, χ, hχ, h01, hOne, hK₂Supp, hSmooth⟩

end WP.Geometry.HyperbolicCusps
