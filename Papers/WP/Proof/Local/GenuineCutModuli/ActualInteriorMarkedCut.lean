import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChildFineChamberTransport
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurvePeripheral
import Papers.WP.Proof.Local.GenuineCutModuli.ActualFixedComplementAllLabels

/-! Pull an actual interior tuple back in its given order, with equality of deck elements. -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false


open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CoreMarking
open WP.V5.Local.WPSource

universe u v w
open WP.V5.Local.CoreCover WP.V5.GenuineChildCut
open WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)
    {B : BorderedGeometry.{u, v}}
    (C : CoreCoordinateRealization B.surface (BorderedWP.markedImage ρ))
    (β : Fin r → B.curves.Primitive)

theorem interior_marked_cut
    (hs : ∀ i, SimpleTrace B (β i))
    (hd : Pairwise (fun i j => Disjoint (B.curves.trace (β i)) (B.curves.trace (β j)))) :
    IsSimpleCut (BorderedWP.markedImage ρ)
      (fun i => C.markedAxisEquiv.symm (B.curves.representative (β i))) := by
  let b (i) := C.markedAxisEquiv.symm (B.curves.representative (β i))
  have he (i) : B.curves.classOf (C.markedAxisEquiv (b i)) = β i :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative _)
  constructor
  · intro i t ht s hs' h
    exact (C.native_simple_iff_marked B (β i)).mp (hs i) ht hs' (Subtype.ext h)
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨s, rfl⟩, h⟩
    have hh := hd hij
    dsimp only at hh
    rw [← he i,← he j,(C.marked_axis_class_length_trace B.curves (b i)).2,
      (C.marked_axis_class_length_trace B.curves (b j)).2] at hh
    exact Set.disjoint_left.mp hh ⟨_,mem_range_self t,rfl⟩
      ⟨_,mem_range_self s,congrArg C.point (Subtype.ext h)⟩

theorem physical_tuple_reference_cut
    (hi : ∀ i, B.curves.trace (β i) ⊆ intrinsicInterior B)
    (hs : ∀ i, SimpleTrace B (β i))
    (hd : Pairwise (fun i j => Disjoint (B.curves.trace (β i)) (B.curves.trace (β j)))) :
    ∃ d : Fin r → PSLAxis R.val, IsSimpleCut R.val d ∧
      ∀ i, (d i).deck = primitiveReferenceWord ρ C (β i) := by
  let Γ := BorderedWP.markedImage ρ
  let b (i) := C.markedAxisEquiv.symm (B.curves.representative (β i))
  let f := markedReferenceDeckEquiv ρ
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have hAct (x : Deck Γ) (z : ℍ) :
      F.symm ((x : PSL2) • z) = (f.symm x : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    change _ = ((f (f.symm x) : Deck Γ) : PSL2) • z
    rw [f.apply_symm_apply]
  have hax (i : Fin r) : IsAxial (f.symm (b i).deck : PSL2) := by
    obtain ⟨x,hx⟩ := primitiveReferenceWord_has_axial_reference ρ C (β i) (hi i)
    change IsAxial (primitiveReferenceWord ρ C (β i) : PSL2)
    rw [← hx]
    exact ⟨x.axis,x.isometry,x.period,x.period_pos,x.translates⟩
  obtain ⟨d,hd',hs'⟩ := exists_geometrically_transported_simple_axes Γ R.val b
    (interior_marked_cut ρ C β hs hd) f.symm F.symm hAct hax
  exact ⟨d,hs',hd'⟩

end WP.V5.Local.BorderedSource
