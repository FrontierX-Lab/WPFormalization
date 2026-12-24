import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSignedCuspPlacement

/-! Give each actual unoriented cusp its positive written displacement in
the original frame, without changing its physical end or primitive class. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Spectral.RelativeGeodesic

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Orient the actual primitive cusp generator by its original frame. -/
def positiveCuspDeck (c : ParabolicCuspClass Γ) : Γ :=
  if 0 < cuspClassShift Γ c then (cuspClassPrimitive Γ c).val else
    (cuspClassPrimitive Γ c).val⁻¹

theorem positiveCuspDeck_primitive (c : ParabolicCuspClass Γ) :
    positiveCuspDeck Γ c ∈ primitiveParabolics Γ := by
  let a := cuspClassPrimitive Γ c
  unfold positiveCuspDeck
  split
  · exact a.property
  · refine ⟨inv_ne_one.mpr a.property.1, ?_, primitive_inverse a.val a.property.2.2⟩
    rw [Subgroup.coe_inv, Axial.Uniqueness.trace_inv]
    exact a.property.2.1

theorem positiveCuspDeck_frame (c : ParabolicCuspClass Γ) :
    inFrame (cuspClassFrame Γ c) (positiveCuspDeck Γ c).val =
      unipotent |cuspClassShift Γ c| ∨
    inFrame (cuspClassFrame Γ c) (positiveCuspDeck Γ c).val =
      -unipotent |cuspClassShift Γ c| := by
  by_cases hp : 0 < cuspClassShift Γ c
  · rw [positiveCuspDeck, ite_eq_left hp, abs_of_pos hp]
    exact cuspClassFrame_form Γ c
  · rw [positiveCuspDeck, ite_eq_right hp, abs_of_nonpos (le_of_not_gt hp), Subgroup.coe_inv]
    exact original_cusp_frame_inverse _ _ _ (cuspClassFrame_form Γ c)

theorem positiveCuspDeck_region (c : ParabolicCuspClass Γ) (e : ℝ) :
    cuspRegion Γ e (positiveCuspDeck Γ c) = cuspClassRegionAt Γ e c := by
  rw [cuspClassRegionAt_representative, positiveCuspDeck]
  split
  · rfl
  · change OrbitSurface.projection Γ '' displacementRegion (cuspClassPrimitive Γ c).val.val⁻¹ e =
      OrbitSurface.projection Γ '' displacementRegion (cuspClassPrimitive Γ c).val.val e
    rw [displacementRegion_inv]

theorem positiveCuspDeck_class (c : ParabolicCuspClass Γ) :
    (Quotient.mk (parabolicCuspSetoid Γ)
      ⟨positiveCuspDeck Γ c, positiveCuspDeck_primitive Γ c⟩ : ParabolicCuspClass Γ) = c := by
  refine Eq.trans (b := Quotient.mk (parabolicCuspSetoid Γ) (cuspClassPrimitive Γ c))
    ?_ (Quotient.out_eq c)
  apply (parabolicCuspClass_eq_iff Γ _ _).mpr
  refine ⟨1, ?_⟩
  by_cases h : 0 < cuspClassShift Γ c
  · left
    simp [positiveCuspDeck, h, cuspClassPrimitive]
  · right
    simp [positiveCuspDeck, h, cuspClassPrimitive]

/-- The normalized deck of a distinct original cusp class is excluded
from every conjugate of the positive deck's cyclic group. -/
theorem positiveCuspDeck_excludes_other_zpowers {c d : ParabolicCuspClass Γ}
    (hcd : c ≠ d) (a : Γ) :
    ((a⁻¹ * positiveCuspDeck Γ d * a : Γ) : SL(2, ℝ)) ∉
      Subgroup.zpowers (positiveCuspDeck Γ c).val := by
  intro hpow
  obtain ⟨n, he⟩ := Subgroup.mem_zpowers_iff.mp hpow
  let γ := positiveCuspDeck Γ c
  let δ := positiveCuspDeck Γ d
  have hEq : a⁻¹ * δ * a = γ ^ n := by
    apply Subtype.ext
    exact he.symm
  have hδ := positiveCuspDeck_primitive Γ d
  have hPrim : ∀ η : Γ, ∀ k : ℕ, 2 ≤ k → η ^ k ≠ a⁻¹ * δ * a := by
    simpa only [inv_inv] using primitive_conjugate a⁻¹ δ hδ.2.2
  have hNe : a⁻¹ * δ * a ≠ 1 := by
    intro h
    apply hδ.1
    calc
      δ = a * (a⁻¹ * δ * a) * a⁻¹ := by group
      _ = 1 := by rw [h, mul_one, mul_inv_cancel]
  have hClasses : (Quotient.mk (parabolicCuspSetoid Γ) ⟨γ, positiveCuspDeck_primitive Γ c⟩ :
      ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) ⟨δ, positiveCuspDeck_primitive Γ d⟩ := by
    apply (parabolicCuspClass_eq_iff Γ _ _).mpr
    refine ⟨a, ?_⟩
    have h : δ = a * (a⁻¹ * δ * a) * a⁻¹ := by group
    rcases primitive_zpow_exponent γ _ hNe hPrim n hEq with hn | hn
    · left
      simpa only [hEq, hn, zpow_one] using h
    · right
      simpa only [hEq, hn, zpow_neg_one] using h
  exact hcd ((positiveCuspDeck_class Γ c).symm.trans (hClasses.trans (positiveCuspDeck_class Γ d)))

end WP.Spectral.RelativeGeodesic
