import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveCoordinates
import Papers.WP.Proof.Local.CoreMarking.Geometry
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Critical.PantsClusterDomain
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount

/-! The original interior cut gives a nonperipheral reference word.
The zero labels remain parabolic. The positive labels are the actual
frontier axes in the same marked convex lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (intrinsicInterior intrinsicBoundary)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.FN (IsParabolicPSL PeripheralSystem)
open WP.V5.Local.CoreCover WP.V5.Local.CoreMarking
open WP.V5.Local.FullWordCut (axisSet_conjugate axisSet_inv)
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.Critical.PantsCluster (intrinsic_interior_disjoint_boundary)
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

universe u v
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
  {B : BorderedGeometry.{u,v}}
  (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))

/-- Every physical interior primitive represents a genuinely nonperipheral
reference word. This holds for both cusp labels and inherited positive
cuffs and identifies the class needed by a fixed-curve FN cut chart. -/
theorem primitiveReferenceWord_nonperipheral (γ : B.curves.Primitive)
    (hInt : B.curves.trace γ ⊆ intrinsicInterior B) (i : Fin n) :
    ¬ pslConjugateOrInverse (P.generator i) (primitiveReferenceWord ρ C γ) := by
  let Γ := BorderedWP.markedImage ρ
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let w := primitiveReferenceWord ρ C γ
  let e := markedReferenceDeckEquiv ρ
  have hWord : ρ.val.hom w = (a.deck : PSL2) :=
    congrArg Subtype.val (e.apply_symm_apply a.deck)
  intro h
  rcases eq_or_lt_of_le (ρ.property.nonnegative i) with hZero | hPos
  · have hPar := (ρ.property.cusps w).mpr (by
      obtain ⟨d,hEq | hEq⟩ := h
      · exact ⟨i,d,1,hZero.symm,one_ne_zero,by simpa only [zpow_one] using hEq⟩
      · exact ⟨i,d,-1,hZero.symm,neg_ne_zero.mpr one_ne_zero,by simpa only [zpow_neg_one] using hEq⟩)
    rw [hWord] at hPar
    exact parabolic_not_axial hPar ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  · have hFront := ρ.property.boundary_frontier i hPos
    obtain ⟨d,hEq⟩ := h
    have hMapped : axisSet (a.deck : PSL2) =
        (fun z : ℍ => ρ.val.hom d • z) '' axisSet (ρ.val.hom (P.generator i)) := by
      rw [←hWord]
      rcases hEq with hEq | hEq
      · change w = _ at hEq
        rw [hEq,map_mul,map_mul,map_inv,axisSet_conjugate]
      · change w = _ at hEq
        rw [hEq,map_mul,map_mul,map_inv,map_inv,axisSet_conjugate,axisSet_inv]
    have hInto : axisSet (a.deck : PSL2) ⊆ frontier (coreDomain Γ.val.group) := by
      rw [hMapped]
      rintro _ ⟨z,hz,rfl⟩
      have hd : (e d : PSL2) = ρ.val.hom d := rfl
      rw [←hd]
      exact coreFrontier_invariant Γ (e d) (hFront hz)
    have hLift : a.axis 0 ∈ axisSet (a.deck : PSL2) := by
      rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates]
      exact mem_range_self 0
    have hNativeFront : C.coordinate • a.axis 0 ∈ frontier B.surface.domain := by
      let f : ℍ ≃ₜ ℍ := Homeomorph.smul C.coordinate
      rw [C.domain_eq]
      change f (a.axis 0) ∈ frontier (f '' coreDomain Γ.val.group)
      rw [←f.image_frontier]
      exact mem_image_of_mem _ (hInto hLift)
    have hTrace : B.surface.project (C.coordinate • a.axis 0) ∈ B.curves.trace γ := by
      change B.surface.project ((C.markedAxisEquiv a).axis 0) ∈ B.curves.trace γ
      rw [C.markedAxisEquiv.apply_symm_apply (B.curves.representative γ)]
      exact mem_image_of_mem _ (mem_range_self 0)
    exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B) (hInt hTrace)
      (mem_image_of_mem _ hNativeFront)

/-- The same word of an interior curve has an actual primitive geodesic
axis on the fixed reference surface. Its nonperipheral support comes
from the original marked convex core. -/
theorem primitiveReferenceWord_has_axial_reference (γ : B.curves.Primitive)
    (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    ∃ a : PSLAxis R.val, a.deck = primitiveReferenceWord ρ C γ := by
  let w := primitiveReferenceWord ρ C γ
  have hPrim := (primitiveReferenceWord_length ρ C γ).1
  have hNot : ¬IsParabolicPSL (w : PSL2) := by
    intro hPar
    obtain ⟨i,d,m,_,hEq⟩ := (P.complete w).mp hPar
    have hPower : w = (MulAut.conj d (P.generator i)) ^ m := by
      rw [←map_zpow]
      exact hEq
    apply primitiveReferenceWord_nonperipheral ρ C γ hInt i
    rcases eq_or_inv_of_primitive_zpow _ w hPrim.2 m hPower with h | h
    · exact ⟨d,Or.inl h⟩
    · exact ⟨d,Or.inr (by simpa only [MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc] using h)⟩
  have hOne : (w : PSL2) ≠ 1 := fun h => hPrim.1 (Subtype.ext h)
  have hAx : IsAxial (w : PSL2) := by
    by_contra h
    exact hNot ((parabolic_iff_not_axial_of_deck R.val _ w.property hOne).mpr h)
  obtain ⟨f,hf,t,ht,hTrans⟩ := hAx
  exact ⟨⟨w,f,hf,t,ht,hTrans,hPrim.2⟩,rfl⟩

end WP.V5.Local.BorderedSource
