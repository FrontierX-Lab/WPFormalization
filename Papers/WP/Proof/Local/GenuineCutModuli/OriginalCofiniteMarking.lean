import Papers.WP.Proof.Local.BorderedSource.ReferenceNonperipheralAxes

/-! The actual cofinite marking uses the original holonomy deck
equivalence and preserves the axial type of its words. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 990000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (ρ : FN.MarkedRepresentation P)
local notation "Γ" => FN.markedImage ρ

/-- The actual faithful source marking as an equivalence onto the
original complete holonomy deck group. -/
def originalMarkedCofiniteDeckEquiv : Deck R.val ≃* Deck Γ :=
  MulEquiv.ofBijective ρ.val.hom.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr ρ.property.faithful,
      MonoidHom.rangeRestrict_surjective _⟩

/-- The original cofinite marking preserves axial type in both
orientations on the actual nontrivial deck words. -/
theorem originalMarkedCofiniteDeckEquiv_axial (d : Deck R.val) :
    IsAxial (originalMarkedCofiniteDeckEquiv ρ d : PSL2) ↔ IsAxial (d : PSL2) := by
  let e := originalMarkedCofiniteDeckEquiv ρ
  by_cases hd : d = 1
  · simp only [hd,map_one,Subgroup.coe_one]
  · have hne : (d : PSL2) ≠ 1 := fun he => hd (Subtype.ext he)
    have hne' : (e d : PSL2) ≠ 1 := fun he => hd (e.injective ((Subtype.ext he).trans e.map_one.symm))
    have h := ρ.property.typePreserving d
    change IsParabolicPSL (e d : PSL2) ↔ IsParabolicPSL (d : PSL2) at h
    have hp := parabolic_iff_not_axial_of_deck R.val _ d.property hne
    have hp' := parabolic_iff_not_axial_of_deck Γ _ (e d).property hne'
    exact not_iff_not.mp (hp'.symm.trans (h.trans hp))

end WP.V5.GenuineChildCut
