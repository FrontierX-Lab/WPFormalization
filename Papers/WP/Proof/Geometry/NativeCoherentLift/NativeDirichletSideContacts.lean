import Papers.WP.Proof.Geometry.NativeCoherentLift.CompactNativeDirichlet
import Papers.WP.Proof.Geometry.NormalizedEdgeForms
import Papers.WP.Proof.Geometry.ActualDirichletContacts

/-! Retain the original effective projective matrix in each closed-cell
fiber, and locate its actual supporting affine side contact. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.CyclicBoundary

theorem native_closed_dirichlet_fibre_contact
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    (x y : nativeClosedDirichlet Γ) :
    projection (nativeSurfaceGroup Γ hTF) x.val =
      projection (nativeSurfaceGroup Γ hTF) y.val ↔
    ∃ a : Γ, dist x.val UpperHalfPlane.I = dist x.val (a • UpperHalfPlane.I) ∧
      y.val = a⁻¹ • x.val := by
  constructor
  · intro he
    obtain ⟨b, hb⟩ := (projection_eq_iff (nativeSurfaceGroup Γ hTF) x.val y.val).mp he
    let z := UpperHalfPlane.I
    have heq₁ : dist x.val (b⁻¹ • z) = dist y.val z := by
      rw [← hb]
      exact ((isometry_smul ℍ (b : PSL2)).dist_eq x.val (b⁻¹ • z)).symm.trans
        (by
          change dist (b • x.val) (b • (b⁻¹ • z)) = _
          rw [smul_inv_smul])
    have heq₂ : dist y.val (b • z) = dist x.val z := by
      rw [← hb]
      exact (isometry_smul ℍ (b : PSL2)).dist_eq x.val z
    refine ⟨b⁻¹, ?_, ?_⟩
    · change dist x.val z = dist x.val (b⁻¹ • z)
      rw [heq₁]
      exact le_antisymm ((x.property b⁻¹).trans_eq heq₁) ((y.property b).trans_eq heq₂)
    · simpa only [inv_inv] using hb.symm
  · rintro ⟨a, _, ha⟩
    rw [ha]
    exact (projection_smul (nativeSurfaceGroup Γ hTF) a⁻¹ x.val).symm

/-- Two distinct real points of the native closed Dirichlet cell that
project together touch a nonconstant original deck bisector on the actual
frontier of the Klein cell. -/
theorem native_closed_dirichlet_fibre_frontier
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    (x y : nativeClosedDirichlet Γ) (hne : x ≠ y)
    (h : projection (nativeSurfaceGroup Γ hTF) x.val =
        projection (nativeSurfaceGroup Γ hTF) y.val) :
    ∃ a : Γ, a ≠ 1 ∧ y.val = a⁻¹ • x.val ∧
      (kleinComparisonAffine UpperHalfPlane.I (a • UpperHalfPlane.I)).contLinear ≠ 0 ∧
      kleinDistanceForm UpperHalfPlane.I (a • UpperHalfPlane.I) (klein x.val) = 0 ∧
      klein x.val ∈ frontier (klein '' nativeClosedDirichlet Γ) := by
  obtain ⟨a, ha, he⟩ := (native_closed_dirichlet_fibre_contact Γ hTF x y).mp h
  have hneA : a ≠ 1 := by
    intro ha1
    exact hne (Subtype.ext (by simpa only [ha1, inv_one, one_smul] using he.symm))
  let z := UpperHalfPlane.I
  let f := kleinComparisonAffine z (a • z)
  have hx : f (klein x.val) = 0 := (dist_eq_iff_kleinDistanceForm_zero z (a • z) x.val).mp ha
  have hLin : f.contLinear ≠ 0 := by
    intro h0
    have hNorm := f.contLinear_map_vsub (klein z) (klein x.val)
    rw [h0, hx] at hNorm
    have hZero : f (klein z) = 0 := by
      change 0 = f (klein z) - 0 at hNorm
      linarith
    have hDist := (dist_eq_iff_kleinDistanceForm_zero z (a • z) z).mpr hZero
    have hFix : a • z = z := (dist_eq_zero.mp (hDist.symm.trans (dist_self z))).symm
    apply hneA
    apply WP.V5.RootedHolonomy.eq_one_of_fixed_of_discrete_no_finite_order Γ _ a z hFix
    intro b hb
    obtain ⟨n, hn, hn'⟩ := hb.exists_pow_eq_one
    exact hTF b n hn hn'
  have hSide : ∀ w ∈ klein '' nativeClosedDirichlet Γ, f w ≤ 0 := by
    rintro _ ⟨p, hp, rfl⟩
    exact (dist_le_iff_klein_halfplane z (a • z) p).mp (hp a)
  exact ⟨a, hneA, he, hLin, hx,
    supporting_zero_mem_frontier _ f hLin hSide ⟨x.val, x.property, rfl⟩ hx⟩

end WP.V5.Stage1.CoherentLift
