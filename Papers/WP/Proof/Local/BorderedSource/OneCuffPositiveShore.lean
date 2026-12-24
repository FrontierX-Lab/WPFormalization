import Papers.WP.Proof.Local.BorderedSource.SingletonWaistAway
import Papers.WP.Proof.Local.BorderedSource.OneCuffAwayArea

/-! An original simple inside cut with positive away area identifies
one genuine finite-area complementary component of the full marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane

namespace WP.V5.Local.BorderedSource

open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry (BoundaryRealization curveParam intrinsicInterior intrinsicBoundary SimpleTrace)
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (waistOpenSide)
open WP.Critical.PantsCluster (intrinsic_interior_disjoint_boundary)

universe u v

/-- The positive original away area, as in the attachment selector,
belongs to one actual opposite component and is exactly its full
marked physical area. -/
theorem actual_one_cuff_positive_away_side_component {B : BorderedGeometry.{u,v}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization B.surface Γ)
    (R : BoundaryRealization B) (hb : B.boundaries = 1) (j : Fin B.boundaries)
    (γ : B.curves.Primitive) (hs : SimpleTrace B γ) (hInt : B.curves.trace γ ⊆ intrinsicInterior B) :
    let root := curveParam B (R.curve j) 0
    let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
    let a := C.markedAxisEquiv.symm (B.curves.representative γ)
    let W := projection Γ '' axisSet (a.deck : PSL2)
    0 < B.surface.area U →
    ∃ (x : ℍ) (hx : x ∈ coreDomain Γ.val.group) (y : ℍ),
      C.point ⟨projection Γ x,⟨x,hx,rfl⟩⟩ = root ∧
      projection Γ y ∈ Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x ∧
      B.surface.area U = area Γ (waistOpenSide Γ (a.deck : PSL2) y) ∧
      area Γ (waistOpenSide Γ (a.deck : PSL2) y) ≠ ⊤ := by
  let root := curveParam B (R.curve j) 0
  let U := (B.curves.trace γ)ᶜ \ connectedComponentIn (B.curves.trace γ)ᶜ root
  let a := C.markedAxisEquiv.symm (B.curves.representative γ)
  let W := projection Γ '' axisSet (a.deck : PSL2)
  dsimp only
  intro hPos
  obtain ⟨x,hx,hRead,hArea⟩ := actual_one_cuff_away_area_eq_full_marked l C R hb j γ hInt
  have hClass : B.curves.classOf (C.markedAxisEquiv a) = γ :=
    (congrArg B.curves.classOf (C.markedAxisEquiv.apply_symm_apply _)).trans
      (B.curves.class_representative γ)
  obtain ⟨hLen,hTrace⟩ := C.marked_axis_class_length_trace B.curves a
  rw [hClass] at hLen hTrace
  have hRoot : projection Γ x ∉ W := by
    rintro ⟨z,hz,hzx⟩
    have hr : root ∈ B.curves.trace γ := by
      rw [axisSet_eq_range _ _ a.isometry _ a.period_pos a.translates] at hz
      obtain ⟨t,rfl⟩ := hz
      have hp : markedAxisCorePoint a t = (⟨projection Γ x,⟨x,hx,rfl⟩⟩ : CorePoint Γ) :=
        Subtype.ext hzx
      rw [hTrace]
      exact ⟨markedAxisCorePoint a t,mem_range_self t,(congrArg C.point hp).trans hRead⟩
    have hBd : root ∈ intrinsicBoundary B := R.cover ▸
      mem_iUnion.mpr ⟨j,mem_image_of_mem _ (mem_range_self 0)⟩
    exact Set.disjoint_left.mp (intrinsic_interior_disjoint_boundary B) (hInt hr) hBd
  let V := Wᶜ \ waistOpenSide Γ (a.deck : PSL2) x
  change B.surface.area U = area Γ V at hArea
  have hV : V.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h,measure_empty] at hArea
    exact hPos.ne' hArea
  obtain ⟨z,hZ⟩ := hV
  obtain ⟨y,rfl⟩ := projection_surjective Γ z
  have hMark : InjOn (markedAxisCorePoint a) (Ico 0 a.period) := by
    rw [←hLen]
    exact (CoreCoordinateRealization.native_simple_iff_marked B C γ).mp hs
  have hSimple : InjOn (fun t => projection Γ (a.axis t)) (Ico 0 a.period) := by
    intro s hs' t ht' h
    exact hMark hs' ht' (Subtype.ext h)
  have hVeq := singleton_waist_away_eq_component Γ a hSimple x y hRoot hZ.1 hZ.2
  change V = _ at hVeq
  rw [hVeq] at hArea
  have hFinite : B.surface.area U ≠ ⊤ :=
    ne_top_of_le_ne_top B.surface.finite_area (measure_mono (subset_univ U))
  exact ⟨x,hx,y,hRead,hZ,hArea,hArea ▸ hFinite⟩

end WP.V5.Local.BorderedSource
