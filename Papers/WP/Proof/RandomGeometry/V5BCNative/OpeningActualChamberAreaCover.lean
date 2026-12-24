import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberPieces
import Papers.WP.Proof.Geometry.CuspOpeningSeamNull
import Papers.WP.Proof.Geometry.CuspOpeningActualCoreCutoff

/-! The exact old chamber and wedge cover the original projected
core up to their null seams. The same pieces are used for the
complete opened quotient's weak energy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical Topology ENNReal

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Spectral.NativeCorePI1Proof
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicGaussBonnet

/-- The interior of the literal retained old piece is the actual
unchanged integration chart for O.2. -/
def actualOpeningOldInterior {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) : Set ℍ :=
  interior (actualOpeningBaseDomain D d .old)

theorem actual_opening_old_interior_consumes_one_copy
    {t : FiniteTree} (R : FiniteRealization t) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    let S := actualOpeningOldInterior D d
    InjOn (OrbitSurface.projection R.cusps.lift.group) S ∧
      InjOn (OrbitSurface.projection l.group) S := by
  let D := R.geometry.atlas
  let S := actualOpeningOldInterior D d
  apply original_and_opened_projection_injOn_common_chamber R hd.le (U:=S) isOpen_interior
  intro v s
  apply disjoint_left.mpr
  intro z hz hzE
  have hOld := show z ∈ actualOpeningBaseDomain D d .old from interior_subset hz
  have hzC : z ∈ openingPhysicalChamber D 0 := by
    rw [original_chamber_eq_nonnegative_part_of_opening D hd.le]
    exact ⟨hOld.1.1,hOld.2⟩
  exact ((mem_openingPhysicalChamber_iff D 0 z).mp hzC v s) hzE

private theorem actual_opening_chamber_frontier_null {t : FiniteTree}
    (R : FiniteRealization t) (d : ℝ) :
    volume (frontier (openingPhysicalChamber R.geometry.atlas d)) = 0 := by
  let D := R.geometry.atlas
  let := R.verticesFinite
  let : Finite (OpeningFoldIndex t) := Finite.of_injective Subtype.val Subtype.val_injective
  let J := OpeningFoldIndex t × Bool
  have hS : frontier (openingPhysicalChamber D d) ⊆
      ⋃ j : J, frontier (openingFoldExterior D d j.1 j.2) := by
    intro z hz
    obtain ⟨v,s,h⟩ := opening_physical_chamber_frontier_meets_side D d hz
    exact mem_iUnion.mpr ⟨(v,s),h⟩
  exact measure_mono_null hS (measure_iUnion_null fun j =>
    actual_opening_fold_side_volume_zero D d j.1 j.2)

/-- The exact old closed piece and its strict interior differ only
by the actual developed side, axis, and rail null sets. -/
theorem actual_opening_old_closed_piece_ae_interior
    {t : FiniteTree} (R : FiniteRealization t) {d : ℝ} (hd : 0 < d) :
    actualOpeningBaseDomain R.geometry.atlas d .old =ᵐ[volume]
      actualOpeningOldInterior R.geometry.atlas d := by
  let D := R.geometry.atlas
  let P := openingPhysicalChamber D d
  let H := openingTargetHalfDisk d
  let A : Set ℍ := {z | (z.re-1/2)^2+z.im^2 = openingAxisRadius d^2}
  let L : Set ℍ := {z | z.re = 0}
  let C := actualOpeningBaseDomain D d .old
  let U := actualOpeningOldInterior D d
  have hN : volume ((frontier P ∪ A) ∪ L) = 0 :=
    measure_union_null (measure_union_null (actual_opening_chamber_frontier_null R d)
      (volume_semicircle (1/2) _ (openingAxisRadius_pos hd).le)) (volume_vertical_line 0)
  have hS : C \ U ⊆ (frontier P ∪ A) ∪ L := by
    intro z ⟨hz,hzU⟩
    by_contra! hn
    have hzP : z ∈ P := hz.1.1
    have hzPI : z ∈ interior P := (mem_interior_iff_notMem_frontier hzP).mpr (fun h => hn (Or.inl (Or.inl h)))
    have hI : (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2 :=
      (opening_half_disk_circle_iff hd z).mp hz.1.2
    have hStrict := lt_of_le_of_ne hI (fun hh => hn (Or.inl (Or.inr hh)))
    have hzX : 0 ≤ z.re := hz.2
    have hX : 0 < z.re := lt_of_le_of_ne hzX (fun h => hn (Or.inr h.symm))
    let V : Set ℍ := (interior P ∩ {z | (z.re-1/2)^2+z.im^2 < openingAxisRadius d^2}) ∩ {z | 0 < z.re}
    have hCircle : Continuous (fun z : ℍ => (z.re-1/2)^2+z.im^2) := by fun_prop
    have hV : IsOpen V := (isOpen_interior.inter (isOpen_lt hCircle continuous_const)).inter
      (isOpen_lt continuous_const UpperHalfPlane.continuous_re)
    have hVC : V ⊆ C := by
      intro w hw
      have hwX : 0 < w.re := hw.2
      exact ⟨⟨interior_subset hw.1.1,(opening_half_disk_circle_iff hd w).mpr hw.1.2.le⟩,hwX.le⟩
    exact hzU (interior_maximal hVC hV ⟨⟨hzPI,hStrict⟩,hX⟩)
  exact (ae_le_set.mpr (measure_mono_null hS hN)).antisymm interior_subset.eventuallySubset

/-- The actual strict wedge remains on the inside of the true core
cut and is a strict subset of the original positive chamber. -/
theorem actual_native_opening_wedge_subset_base_piece {t : FiniteTree}
    (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4) :
    nativeOpeningWedge d ⊆ actualOpeningBaseDomain D d .wedge := by
  intro z hz
  have hX : z.re < 0 := hz.1.2.2
  have hP : z ∈ openingPhysicalChamber D d := by
    apply (mem_openingPhysicalChamber_iff D d z).mpr
    intro v s he
    by_cases hv : v.val = rootVertex _
    · rw [openingFoldExterior,ite_eq_left hv] at he
      cases s
      · exact lt_asymm (open_wedge_left_rib_sign hd hDR hz) he
      · exact lt_asymm hX (zero_lt_one.trans he)
    · exact lt_asymm hX (opening_other_exterior_under_old_root D d hv s he).2
  exact ⟨⟨hP,(opening_half_disk_circle_iff hd z).mpr hz.2.le⟩,hX.le⟩

theorem actual_opening_closed_wedge_ae_native
    {t : FiniteTree} (D : DevelopingAtlas (.inl t)) {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    actualOpeningBaseDomain D d .wedge =ᵐ[volume] nativeOpeningWedge d := by
  filter_upwards [closed_native_opening_wedge_ae_eq hd hDR] with z hz
  apply propext
  exact ⟨fun h => hz.mp (actual_opening_chamber_negative_core_in_closed_wedge D hd hDR h.1.1 h.1.2 h.2),
    fun h => actual_native_opening_wedge_subset_base_piece D hd hDR h⟩

private def openingCoreClosedPiece {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    Bool → Set ℍ
  | false => actualOpeningBaseDomain D d .old
  | true => actualOpeningBaseDomain D d .wedge

private def openingCoreOpenPiece {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    Bool → Set ℍ
  | false => actualOpeningOldInterior D d
  | true => nativeOpeningWedge d

private theorem actual_opening_closed_core_piece_cover
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let Γ := openingFoldSurfaceGroup D d hd.le
    let l := openingFoldCoherentLift D d hd.le
    let K := OrbitSurface.projection l.group '' CoreCover.coreDomain (Deck Γ)
    K ⊆ ⋃ i : Bool, OrbitSurface.projection l.group '' openingCoreClosedPiece D d i := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let C := CoreCover.coreDomain (Deck Γ)
  let hInv := lift_core_invariant Γ l
  dsimp only
  rintro q ⟨z,hz,rfl⟩
  have hzCov : z ∈ ⋃ γ : l.group, (fun z : ℍ => γ • z) '' openingPhysicalChamber D d := by
    rw [actual_opening_physical_chambers_cover t R hd]
    exact mem_univ _
  obtain ⟨γ,w,hw,he⟩ := mem_iUnion.mp hzCov
  change γ • w = z at he
  have hwC : w ∈ C := by
    have h := hInv γ⁻¹ z hz
    rwa [←he,inv_smul_smul] at h
  have hwH := actual_opened_core_subset_target_half_disk D hd hwC
  have hEq : OrbitSurface.projection l.group w = OrbitSurface.projection l.group z := by
    rw [←he,OrbitSurface.projection_smul]
  by_cases hx : 0 ≤ w.re
  · exact mem_iUnion.mpr ⟨false,w,⟨⟨hw,hwH⟩,hx⟩,hEq⟩
  · exact mem_iUnion.mpr ⟨true,w,⟨⟨hw,hwH⟩,(lt_of_not_ge hx).le⟩,hEq⟩

/-- The unchanged open chart and the exact wedge exhaust the actual
convex core for both quotient area and lifted weak energy. -/
theorem actual_opening_core_ae_retained_pieces
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d)
    (hDR : d*openingAxisRadius d ≤ 1/4) :
    let D := R.geometry.atlas
    let Γ := openingFoldSurfaceGroup D d hd.le
    let l := openingFoldCoherentLift D d hd.le
    let _ := native_free_of_torsionFree (Deck Γ) Γ.property.2
    let _ := lift_discrete (Deck Γ) l
    let _ := lift_free (Deck Γ) l
    let C := CoreCover.coreDomain (Deck Γ)
    let π := OrbitSurface.projection l.group
    let B := π '' nativeOpeningWedge d ∪ π '' actualOpeningOldInterior D d
    (∀ᵐ q ∂OrbitSurface.area l.group, q ∈ π '' C → q ∈ B) ∧
      (∀ᵐ z : ℍ ∂volume, z ∈ C → π z ∈ B) := by
  let D := R.geometry.atlas
  let Γ := openingFoldSurfaceGroup D d hd.le
  let l := openingFoldCoherentLift D d hd.le
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  let π := OrbitSurface.projection l.group
  let K := π '' C
  have hK : MeasurableSet K := (imageDomain_closed l.group C (lift_core_invariant Γ l)
    (CoreCover.coreDomain_closed (Deck Γ))).measurableSet
  have hO (i : Bool) : IsOpen (openingCoreOpenPiece D d i) := by
    cases i
    · exact isOpen_interior
    · exact isOpen_nativeOpeningWedge d
  have hSame (i : Bool) : openingCoreClosedPiece D d i =ᵐ[volume] openingCoreOpenPiece D d i := by
    cases i
    · exact actual_opening_old_closed_piece_ae_interior R hd
    · exact actual_opening_closed_wedge_ae_native D hd hDR
  have hCover := actual_opening_closed_core_piece_cover t R hd
  have hRead : (⋃ i : Bool, π '' openingCoreOpenPiece D d i) =
      π '' nativeOpeningWedge d ∪ π '' actualOpeningOldInterior D d := by
    ext q
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      cases i
      · exact Or.inr hi
      · exact Or.inl hi
    · rintro (h|h)
      · exact mem_iUnion.mpr ⟨true,h⟩
      · exact mem_iUnion.mpr ⟨false,h⟩
  have hQ := actual_opening_quotient_area_ae_open_cover l.group (openingCoreClosedPiece D d)
    (openingCoreOpenPiece D d) hO hSame K hK hCover
  rw [hRead] at hQ
  refine ⟨hQ,?_⟩
  filter_upwards [actual_opening_ae_replace_projected_pieces l.group (openingCoreClosedPiece D d)
    (openingCoreOpenPiece D d) hSame] with z hz hzC
  rw [←hRead]
  exact hz (hCover (mem_image_of_mem _ hzC))

end WP.V5.Brownian.BC.OpeningHead
