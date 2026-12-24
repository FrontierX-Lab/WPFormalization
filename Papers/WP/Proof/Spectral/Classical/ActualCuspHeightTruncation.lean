import Papers.WP.Proof.Spectral.ActualCuspExclusion.QuarterCore
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.ClosedBandIdentification

/-! Express a compact physical cusp truncation using the exact height charts
and the same double-height collar required by the actual sharp Hardy estimate. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.Classical

open WP.Geometry.HyperbolicModel ConvexDomain Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis WP.V5.Stage1.CuspFourier WP.V5.Spectral.CuspPhysicalArea

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Moving the actual cut deeper by bounded physical cusp bands preserves
compactness of the truncated core, with its shallower collars still inside. -/
theorem exists_actual_cuspHeight_truncation
    [Finite (ParabolicCuspClass Γ)] (C : Set ℍ) (hc : IsClosed C) (hInv : Invariant Γ C)
    (ε : ℝ) (hε : 0 < ε)
    (hTrunc : IsCompact (imageDomain Γ C \ parabolicThinPart Γ ε))
    (hInside : parabolicThinPart Γ ε ⊆ interior (imageDomain Γ C))
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hg : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) :
    ∃ a : ℝ, 1 ≤ a ∧
      (∀ c, actualUnitCuspHeightRegion Γ (P c) (Ioi a) ⊆ interior (imageDomain Γ C)) ∧
      IsCompact (imageDomain Γ C \ ⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a))) := by
  classical
  let r := 1 / (2 * Real.sinh ε)
  have hSin : 0 < Real.sinh ε := Real.sinh_pos_iff.mpr hε
  have hr : 0 < r := by dsimp [r]; positivity
  have hDepth : Real.arsinh (1 / (2 * r)) = ε := by
    have hInvDepth : 1 / (2 * r) = Real.sinh ε := by dsimp [r]; field_simp [hSin.ne']
    rw [hInvDepth, Real.arsinh_sinh]
  have hrReg (c : ParabolicCuspClass Γ) : actualUnitCuspHeightRegion Γ (P c) (Ioi r) =
      cuspClassRegionAt Γ ε c := by
    rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hFrame c) r hr,
      hg c, hDepth]
  let a := max 1 r
  have ha₁ : (1 : ℝ) ≤ a := le_max_left _ _
  have ha₀ : 0 < a := zero_lt_one.trans_le ha₁
  have hta : 0 < 2 * a := by positivity
  refine ⟨a, ha₁, ?_, ?_⟩
  · intro c
    calc
      _ ⊆ actualUnitCuspHeightRegion Γ (P c) (Ioi r) :=
        image_mono (prod_mono_right (Ioi_subset_Ioi (le_max_right _ _)))
      _ ⊆ interior (imageDomain Γ C) := by
        rw [hrReg c]
        apply subset_trans _ hInside
        rw [parabolicThinPart_eq_cuspClassRegions]
        exact subset_iUnion _ c
  let K := imageDomain Γ C \ ⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a))
  let A (c : ParabolicCuspClass Γ) := physicalCuspAnnulus Γ (P c) r (2 * a)
  have hA (c : ParabolicCuspClass Γ) : IsCompact (A c) := by
    dsimp [A]
    rw [← actualCuspBand_eq_physicalCuspAnnulus Γ (g c).val (P c) (hFrame c) r (2 * a) hr hta]
    exact isCompact_actualCuspBand Γ _ _ _ _ one_ne_zero _ _
  have hOpen : IsOpen (⋃ c, actualUnitCuspHeightRegion Γ (P c) (Ioi (2 * a))) := by
    apply isOpen_iUnion
    intro c
    rw [actualUnitCuspHeightRegion_eq_cuspClassRegionAt Γ (P c) (g c) (hFrame c) (2 * a) hta]
    exact isOpen_cuspClassRegionAt Γ _ _
  have hClosed : IsClosed K := (imageDomain_closed Γ C hInv hc).sdiff hOpen
  refine (hTrunc.union (isCompact_iUnion hA)).of_isClosed_subset hClosed ?_
  intro z hz
  by_cases hTh : z ∈ parabolicThinPart Γ ε
  · right
    rw [parabolicThinPart_eq_cuspClassRegions] at hTh
    obtain ⟨c, hcr⟩ := mem_iUnion.mp hTh
    rw [← hrReg c] at hcr
    obtain ⟨p, hp, rfl⟩ := hcr
    have hhi : p.2 ≤ 2 * a := le_of_not_gt (fun hgt => hz.2 (mem_iUnion.mpr ⟨c, p, ⟨hp.1, hgt⟩, rfl⟩))
    refine mem_iUnion.mpr ⟨c, _, ⟨physicalPoint 0 p, ?_, rfl⟩, rfl⟩
    have hCoords := physicalPoint_height_re_im p (hr.trans hp.2)
    exact ⟨hCoords.1 ▸ hp.1, hCoords.2 ▸ ⟨hp.2.le, hhi⟩⟩
  · exact Or.inl ⟨hz.1, hTh⟩

end WP.V5.Spectral.Classical
