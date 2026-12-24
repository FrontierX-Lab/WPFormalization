import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualAttachedStandardWaist
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ActualEmbeddedCyclicGreenCutout

/-! The standard attached original end has the actual two fibre
identities required by the measured Green cutout. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open WP.Geometry.HyperbolicModel ConvexDomain Axial Classification
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.SchulzeExact

/-- Saturation and embedding are both by the same original primitive
cyclic group on the attached standard waist region. -/
theorem actual_attached_standard_waist_saturation_fibres
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hOne : Nat.card (ConnectedComponents (boundary Γ C)) = 1)
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hPrim : ∀ g : Γ, ∀ k : ℕ, 2 ≤ k → g ^ k ≠ γ)
    (i : BoundaryWall C) (hi : range (hyperbolicAxis γ hγ) = i.val)
    (R : ℝ) (hR : R ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let V := wallOutside C o ho i ∪ {x : ℍ | infDist x i.val < R}
    IsOpen V ∧ (∀ h : Subgroup.zpowers γ, ∀ x, h • x ∈ V ↔ x ∈ V) ∧
      ∀ x ∈ V, ∀ y ∈ V, OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        ∃ h : Subgroup.zpowers γ, h • x = y := by
  intro V
  have hForward (h : Subgroup.zpowers γ) (x : ℍ) (hx : x ∈ V) : h • x ∈ V := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    have hp := actual_wallTranslate_primitive_power Γ C hInv γ hγ i hi n
    change (((h : Γ) : SL(2, ℝ)) • x) ∈ V
    rw [← hn,Subgroup.coe_zpow]
    rcases hx with h | h
    · left
      have hf := wallOutside_covariant Γ C hInv hconv o ho (γ ^ n) i x
      rw [hp,Subgroup.coe_zpow] at hf
      exact hf.mpr h
    · right
      have hf := Metric.infDist_image (isometry_smul ℍ ((γ : SL(2, ℝ)) ^ n))
        (x := x) (t := i.val)
      have hI := congrArg Subtype.val hp
      change (fun y : ℍ => ((γ ^ n : Γ) : SL(2, ℝ)) • y) '' i.val = i.val at hI
      rw [Subgroup.coe_zpow] at hI
      rw [hI] at hf
      change infDist (((γ : SL(2, ℝ)) ^ n) • x) i.val < R
      rwa [hf]
  refine ⟨(isOpen_wallOutside C o ho i).union
    (isOpen_lt (continuous_infDist_pt _) continuous_const),?_,?_⟩
  · intro h x
    exact ⟨fun hx => by simpa only [inv_smul_smul] using hForward h⁻¹ (h • x) hx,hForward h x⟩
  · exact actual_zpowers_cutout_fibres γ V
      (actual_attached_standard_waist_fibres Γ C hInv hc hconv hgeo o ho hOne γ hγ hPrim i hi R hR)

end WP.V5.Spectral.SchulzeExact
