import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalEffectiveDeck
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue
import Papers.WP.Proof.Local.WeilPetersson.LabelledCusps

/-! A literal original atlas supplies the labelled cusp geometry required
by the geometric trace calculations on the same quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.RegularizedHeat

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.RegularizedHeat.CuspAtlasCount WP.V5.Stage1.NativePantsCatalogue

/-- The complete labelled trace atlas uses the exact initial matrix deck,
physical charts, and primitive atlas generators. -/
theorem exists_original_labelled_cusp_geometry
    (D : Subgroup SL(2,ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]
    (C : Cusps.CuspAtlas D) :
    ∃ (Γ : SurfaceGroup) (A : LabelledCuspGeometry Γ C.count)
      (h : A.lift.group=D), cast (congrArg Cusps.CuspAtlas h) A.atlas=C := by
  obtain ⟨Γ,l,hℓ,_⟩ := WP.Spectral.RelativeGeodesic.exists_surface_group_with_original_free_matrix_deck D
  have hDisc : DiscreteTopology l.group := hℓ.symm ▸ inferInstanceAs (DiscreteTopology D)
  have hFree : IsCancelSMul l.group ℍ := hℓ.symm ▸ inferInstanceAs (IsCancelSMul D ℍ)
  let _ : DiscreteTopology l.group := hDisc
  let _ : IsCancelSMul l.group ℍ := hFree
  let atlas : Cusps.CuspAtlas l.group := cast (congrArg Cusps.CuspAtlas hℓ.symm) C
  have hCount : atlas.count=C.count := by
    cases hℓ
    rfl
  let labels : Fin C.count ≃ Fin atlas.count := finCongr hCount.symm
  let e₁ : Fin atlas.count ≃ ParabolicCuspClass l.group :=
    Equiv.ofBijective (cuspClass l.group atlas)
      ⟨cuspClass_injective l.group atlas,cuspClass_surjective l.group atlas⟩
  let e := labels.trans e₁
  let r (j : Fin C.count) : primitiveParabolics l.group :=
    ⟨atlas.generator (labels j),generator_primitive l.group atlas (labels j)⟩
  have hr (j : Fin C.count) : (Quotient.mk (parabolicCuspSetoid l.group) (r j) :
      ParabolicCuspClass l.group)=e j := rfl
  obtain ⟨P,hP⟩ := exists_peripheralSystem_of_cusp_representatives Γ l C.count e r hr
  let A : LabelledCuspGeometry Γ C.count := {
    lift := l
    discrete := hDisc
    free := hFree
    atlas := atlas
    labels := labels
    peripheral := P
    generator_eq := fun j => congrArg Subtype.val (hP j) }
  refine ⟨Γ,A,hℓ,?_⟩
  change cast (congrArg Cusps.CuspAtlas hℓ) (cast (congrArg Cusps.CuspAtlas hℓ.symm) C)=C
  cases hℓ
  rfl

end WP.V5.Stage1.RegularizedHeat
