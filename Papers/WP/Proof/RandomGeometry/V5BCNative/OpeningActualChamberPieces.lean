import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningActualChamberCutoff
import Papers.WP.Proof.Geometry.CuspOpeningDeckPasting

/-! Three literal closed pieces suffice for the actual O.2 cutoff.
Their verified common values and locally finite translates supply the
existing distributional pasting construction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory _root_.Topology
open scoped UpperHalfPlane MatrixGroups Classical Topology

namespace WP.V5.Brownian.BC.OpeningHead

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common WP.V5.CuspOpening
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Geometry.HyperbolicModel WP.V5.Spectral.PlanarCutoffs

inductive ActualOpeningPiece where
  | old
  | wedge
  | funnel
  deriving Fintype

abbrev openingPlaneCoords (z : ℍ) : Plane := (z.re,z.im)

theorem openingPlaneCoords_isOpenEmbedding : IsOpenEmbedding openingPlaneCoords := by
  change IsOpenEmbedding (Complex.equivRealProdCLM ∘ UpperHalfPlane.coe)
  exact Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp UpperHalfPlane.isOpenEmbedding_coe

theorem range_openingPlaneCoords : range openingPlaneCoords = upperPlane := by
  ext p
  constructor
  · rintro ⟨z,rfl⟩
    exact z.im_pos
  · intro hp
    exact ⟨⟨⟨p.1,p.2⟩,hp⟩,Prod.eta p⟩

/-- The original unchanged chamber, the physical wedge and the
constant exterior meet along their genuine closed seams. -/
def actualOpeningBaseDomain {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ) :
    ActualOpeningPiece → Set ℍ
  | .old => (openingPhysicalChamber D d ∩ openingTargetHalfDisk d) ∩ {z | 0 ≤ z.re}
  | .wedge => (openingPhysicalChamber D d ∩ openingTargetHalfDisk d) ∩ {z | z.re ≤ 0}
  | .funnel => openingPhysicalChamber D d ∩ {z | openingAxisRadius d^2 ≤ (z.re-1/2)^2+z.im^2}

theorem isClosed_actualOpeningBaseDomain {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) (i : ActualOpeningPiece) :
    IsClosed (actualOpeningBaseDomain D d i) := by
  have hP := isClosed_openingPhysicalChamber D d
  have hCircle : Continuous (fun z : ℍ => (z.re-1/2)^2+z.im^2) := by fun_prop
  have hH : IsClosed (openingTargetHalfDisk d) := by
    rw [show openingTargetHalfDisk d = {z : ℍ | (z.re-1/2)^2+z.im^2 ≤ openingAxisRadius d^2} from
      Set.ext (opening_half_disk_circle_iff hd)]
    exact isClosed_le hCircle continuous_const
  cases i
  · exact (hP.inter hH).inter (isClosed_le continuous_const UpperHalfPlane.continuous_re)
  · exact (hP.inter hH).inter (isClosed_le UpperHalfPlane.continuous_re continuous_const)
  · exact hP.inter (isClosed_le continuous_const hCircle)

theorem actual_opening_base_pieces_cover_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) {z : ℍ} (hz : z ∈ openingPhysicalChamber D d) :
    ∃ i : ActualOpeningPiece, z ∈ actualOpeningBaseDomain D d i := by
  by_cases hi : z ∈ openingTargetHalfDisk d
  · by_cases h : 0 ≤ z.re
    · exact ⟨.old,⟨⟨hz,hi⟩,h⟩⟩
    · exact ⟨.wedge,⟨⟨hz,hi⟩,(lt_of_not_ge h).le⟩⟩
  · exact ⟨.funnel,⟨hz,(lt_of_not_ge ((not_congr (opening_half_disk_circle_iff hd z)).mp hi)).le⟩⟩

theorem actual_opening_base_domain_subset_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (d : ℝ) (i : ActualOpeningPiece) : actualOpeningBaseDomain D d i ⊆ openingPhysicalChamber D d := by
  cases i
  · exact inter_subset_left.trans inter_subset_left
  · exact inter_subset_left.trans inter_subset_left
  · exact inter_subset_left

/-- The Euclidean closure adds ideal endpoints only. On the actual
upper half-plane it is exactly the original closed piece. -/
def actualOpeningBaseTile {t : FiniteTree} (D : DevelopingAtlas (.inl t)) (d : ℝ)
    (i : ActualOpeningPiece) : Set Plane :=
  closure (openingPlaneCoords '' actualOpeningBaseDomain D d i)

theorem actual_opening_base_tile_mem_iff {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    {d : ℝ} (hd : 0 < d) (i : ActualOpeningPiece) (z : ℍ) :
    openingPlaneCoords z ∈ actualOpeningBaseTile D d i ↔ z ∈ actualOpeningBaseDomain D d i := by
  let e := openingPlaneCoords_isOpenEmbedding
  change z ∈ openingPlaneCoords ⁻¹' closure (openingPlaneCoords '' actualOpeningBaseDomain D d i) ↔ _
  rw [e.isOpenMap.preimage_closure_eq_closure_preimage e.continuous,preimage_image_eq _ e.injective,
    (isClosed_actualOpeningBaseDomain D hd i).closure_eq]

def actualOpeningBaseValue (Δ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Δ → ℝ) (d Y : ℝ) :
    ActualOpeningPiece → Plane → ℝ
  | .old => originalRealLift Δ φ
  | .wedge => originalOpeningWedgeCutoff d Y (logOpeningTrace (oldQuotientRailTrace Δ φ))
  | .funnel => 1

theorem actual_opening_base_value_eq_chamber {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (Δ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Δ → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4) (hY₀ : 0 < Y) (hY : Y < openingRibHeight d)
    (hAll : ∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
      φ (OrbitSurface.projection Δ (openingRailPoint x y hy)) = 1)
    (i : ActualOpeningPiece) (z : ℍ) (hz : z ∈ actualOpeningBaseDomain D d i) :
    actualOpeningBaseValue Δ φ d Y i (openingPlaneCoords z) = actualOpeningChamberCutoff Δ φ d Y z := by
  cases i
  · exact (old_opening_plane_lift_projection Δ φ z).trans
      (actual_opening_chamber_cutoff_on_retained_old Δ φ hz.1.2 hz.2).symm
  · have hW := actual_opening_chamber_negative_core_in_closed_wedge D hd hDR hz.1.1 hz.1.2 hz.2
    have hTrace (y : ℝ) (hy : Y ≤ y) : logOpeningTrace (oldQuotientRailTrace Δ φ) y = 1 := by
      have h : 0 < y := hY₀.trans_le hy
      rw [oldQuotientRailTrace_left Δ φ h]
      exact hAll y hy h 0
    exact (actual_opening_chamber_cutoff_on_closed_wedge Δ φ hd hDR hTrace hz.1.2 hW).symm
  · change 1 = actualOpeningChamberCutoff Δ φ d Y z
    by_cases hC : z ∈ openingTargetHalfDisk d
    · have hAx := (opening_target_axis_eq_semicircle hd z).mpr
        (((opening_half_disk_circle_iff hd z).mp hC).antisymm hz.2)
      exact (actual_opening_chamber_cutoff_eq_one_on_waist D Δ φ hd hY hAll hz.1 hAx).symm
    · exact (ite_eq_right hC).symm

theorem actual_opening_deck_tiles_cover
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    ∀ p ∈ upperPlane, ∃ i, p ∈ openingDeckTile l.group (actualOpeningBaseTile D d) i := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  dsimp only
  intro p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  have hz : z ∈ ⋃ γ : l.group, (fun z : ℍ => γ • z) '' openingPhysicalChamber D d := by
    rw [actual_opening_physical_chambers_cover t R hd]
    exact mem_univ _
  obtain ⟨γ,w,hw,he⟩ := mem_iUnion.mp hz
  obtain ⟨i,hi⟩ := actual_opening_base_pieces_cover_chamber D hd hw
  refine ⟨(γ,i),hp,?_⟩
  change moebiusPlane (γ:SL(2,ℝ))⁻¹ (z.re,z.im) ∈ actualOpeningBaseTile D d i
  rw [moebiusPlane_actual]
  have hEq : (γ:SL(2,ℝ))⁻¹ • z = w := by
    change γ⁻¹ • z = w
    change γ • w = z at he
    rw [←he,inv_smul_smul]
  rw [hEq]
  exact (actual_opening_base_tile_mem_iff D hd i w).mpr hi

theorem actual_opening_deck_value_eq_projected_chamber
    {t : FiniteTree} (R : FiniteRealization t) (φ : OrbitSurface R.cusps.lift.group → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4) (hY₀ : 0 < Y) (hY : Y < openingRibHeight d)
    (hAll : ∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
      φ (OrbitSurface.projection R.cusps.lift.group (openingRailPoint x y hy)) = 1) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    ∀ (i : l.group × ActualOpeningPiece) (z w : ℍ),
      openingPlaneCoords z ∈ openingDeckTile l.group (actualOpeningBaseTile D d) i →
      w ∈ openingPhysicalChamber D d →
      OrbitSurface.projection l.group z = OrbitSurface.projection l.group w →
      openingDeckValue l.group (actualOpeningBaseValue R.cusps.lift.group φ d Y) i (openingPlaneCoords z) =
        actualOpeningChamberCutoff R.cusps.lift.group φ d Y w := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  let Δ := R.cusps.lift.group
  dsimp only
  intro i z w hz hw he
  let u := ((i.1 : SL(2,ℝ))⁻¹ • z)
  have hu : u ∈ actualOpeningBaseDomain D d i.2 := by
    have hu' := hz.2
    change moebiusPlane (i.1:SL(2,ℝ))⁻¹ (z.re,z.im) ∈ actualOpeningBaseTile D d i.2 at hu'
    rw [moebiusPlane_actual] at hu'
    exact (actual_opening_base_tile_mem_iff D hd i.2 u).mp hu'
  have huP := actual_opening_base_domain_subset_chamber D d i.2 hu
  have hp : OrbitSurface.projection l.group u = OrbitSurface.projection l.group w :=
    (OrbitSurface.projection_smul l.group i.1⁻¹ z).trans he
  have hTrace (y : ℝ) (hy : Y ≤ y) : logOpeningTrace (oldQuotientRailTrace Δ φ) y = 1 := by
    rw [oldQuotientRailTrace_left Δ φ (hY₀.trans_le hy)]
    exact hAll y hy (hY₀.trans_le hy) 0
  unfold openingDeckValue
  rw [moebiusPlane_actual]
  exact (actual_opening_base_value_eq_chamber D Δ φ hd hDR hY₀ hY hAll i.2 u hu).trans
    (actual_opening_chamber_cutoff_eq_on_deck_fibres R φ hd hDR hTrace huP hw hp)

theorem actual_opening_deck_values_agree
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (φ : OrbitSurface R.cusps.lift.group → ℝ)
    {d Y : ℝ} (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4) (hY₀ : 0 < Y) (hY : Y < openingRibHeight d)
    (hAll : ∀ y ≥ Y, ∀ (hy : 0 < y) (x : ℝ),
      φ (OrbitSurface.projection R.cusps.lift.group (openingRailPoint x y hy)) = 1) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    let tile := openingDeckTile l.group (actualOpeningBaseTile D d)
    let f := openingDeckValue l.group (actualOpeningBaseValue R.cusps.lift.group φ d Y)
    ∀ p ∈ upperPlane, ∀ i j, p ∈ tile i → p ∈ tile j → f i p = f j p := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  dsimp only
  intro p hp i j hi hj
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
  have hz : z ∈ ⋃ γ : l.group, (fun z : ℍ => γ • z) '' openingPhysicalChamber D d := by
    rw [actual_opening_physical_chambers_cover t R hd]
    exact mem_univ _
  obtain ⟨γ,w,hw,he⟩ := mem_iUnion.mp hz
  change γ • w = z at he
  have hw' : OrbitSurface.projection l.group z = OrbitSurface.projection l.group w := by
    rw [←he,OrbitSurface.projection_smul]
  apply (actual_opening_deck_value_eq_projected_chamber R φ hd hDR hY₀ hY hAll i z w hi hw hw').trans
  exact (actual_opening_deck_value_eq_projected_chamber R φ hd hDR hY₀ hY hAll j z w hj hw hw').symm

theorem actual_opening_deck_tiles_finite_on_compact
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) {d : ℝ} (hd : 0 < d) :
    let D := R.geometry.atlas
    let l := openingFoldCoherentLift D d hd.le
    ∀ K : Set Plane, IsCompact K → K ⊆ upperPlane →
      {i : l.group × ActualOpeningPiece |
        (K ∩ openingDeckTile l.group (actualOpeningBaseTile D d) i).Nonempty}.Finite := by
  let D := R.geometry.atlas
  let l := openingFoldCoherentLift D d hd.le
  dsimp only
  intro K hK hUp
  let S := openingPlaneCoords ⁻¹' K
  have hS : IsCompact S := by
    apply openingPlaneCoords_isOpenEmbedding.isEmbedding.isCompact_iff.mpr
    rwa [image_preimage_eq_inter_range,range_openingPlaneCoords,inter_eq_left.mpr hUp]
  let A : Set l.group := {γ | (((fun z : ℍ => γ • z) '' openingPhysicalChamber D d) ∩ S).Nonempty}
  have hA : A.Finite :=
    (actual_opening_physical_chambers_locallyFinite t R hd).finite_nonempty_inter_compact hS
  apply (hA.prod (Set.toFinite (univ : Set ActualOpeningPiece))).subset
  rintro i ⟨p,hp,hTile⟩
  let z : ℍ := ⟨⟨p.1,p.2⟩,hUp hp⟩
  let u := ((i.1 : SL(2,ℝ))⁻¹ • z)
  have hu : u ∈ actualOpeningBaseDomain D d i.2 := by
    have hu' := hTile.2
    change moebiusPlane (i.1 : SL(2,ℝ))⁻¹ (z.re,z.im) ∈ actualOpeningBaseTile D d i.2 at hu'
    rw [moebiusPlane_actual] at hu'
    exact (actual_opening_base_tile_mem_iff D hd i.2 u).mp hu'
  have he : i.1 • u = z := smul_inv_smul i.1 z
  exact ⟨⟨z,⟨u,actual_opening_base_domain_subset_chamber D d i.2 hu,he⟩,hp⟩,mem_univ _⟩


theorem actual_opening_base_values_range {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (Δ : Subgroup SL(2,ℝ)) (φ : OrbitSurface Δ → ℝ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4) (hφ : ∀ q, φ q ∈ Icc (0:ℝ) 1) :
    ∀ i (p : Plane), p ∈ upperPlane ∩ actualOpeningBaseTile D d i →
      actualOpeningBaseValue Δ φ d Y i p ∈ Icc (0:ℝ) 1 := by
  intro i p hp
  let z : ℍ := ⟨⟨p.1,p.2⟩,hp.1⟩
  have hz := (actual_opening_base_tile_mem_iff D hd i z).mp hp.2
  cases i
  · change originalRealLift Δ φ (z.re,z.im) ∈ Icc (0:ℝ) 1
    rw [old_opening_plane_lift_projection]
    exact hφ _
  · have hW := actual_opening_chamber_negative_core_in_closed_wedge D hd hDR hz.1.1 hz.1.2 hz.2
    exact original_opening_wedge_cutoff_on_closed_range Δ φ hφ hd hDR p ⟨hp.1,hW⟩
  · exact ⟨zero_le_one,le_rfl⟩

theorem actual_opening_base_values_compact_lipschitz {t : FiniteTree} (D : DevelopingAtlas (.inl t))
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] (φ : OrbitSurface Δ → ℝ)
    {M : NNReal} (hφ : LipschitzWith M φ) {d Y : ℝ}
    (hd : 0 < d) (hDR : d*openingAxisRadius d ≤ 1/4)
    (hTrace : ∀ y ≥ Y, logOpeningTrace (oldQuotientRailTrace Δ φ) y = 1) :
    ∀ i (K : Set Plane), IsCompact K → K ⊆ upperPlane →
      ∃ A : NNReal, LipschitzOnWith A (actualOpeningBaseValue Δ φ d Y i)
        (K ∩ actualOpeningBaseTile D d i) := by
  intro i K hK hUp
  cases i
  · obtain ⟨A,hA⟩ := old_opening_plane_lift_lipschitz_on_compact Δ hφ K hK hUp
    exact ⟨A,hA.mono inter_subset_left⟩
  · obtain ⟨A,hA⟩ := original_opening_wedge_cutoff_on_closed_compact_lipschitz Δ φ hφ hd hDR hTrace K hK hUp
    refine ⟨A,hA.mono ?_⟩
    intro p hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hUp hp.1⟩
    have hz := (actual_opening_base_tile_mem_iff D hd .wedge z).mp hp.2
    exact ⟨hp.1,actual_opening_chamber_negative_core_in_closed_wedge D hd hDR hz.1.1 hz.1.2 hz.2⟩
  · refine ⟨0,LipschitzOnWith.of_dist_le_mul ?_⟩
    intro p hp q hq
    simp [actualOpeningBaseValue]

end WP.V5.Brownian.BC.OpeningHead
