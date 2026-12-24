import Papers.WP.Proof.Local.ConformalWitness.SectorIndices.SignedArcGerms

/-! Signed coordinate indices on actual normalized directions and original
root-sector images. All point carriers and projection maps are unchanged. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.SectorIndices

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.RootSectors WP.V5.Local.ConformalWitness.ThinTubes
open WP.V5.Local.ConformalWitness.SideTransitions WP.V5.Local.ConformalWitness.RibbonOrder
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

/-- Actual nonzero points whose genuine unit direction lies in W. -/
def directionCone (W : Set Circle) : Set ℂ :=
  (Subtype.val : {z : ℂ // z ≠ 0} → ℂ) ''
    {z | unitDirection z.val z.property ∈ W}

theorem mem_directionCone_iff (W : Set Circle) (z : ℂ) :
    z ∈ directionCone W ↔ ∃ hz : z ≠ 0, unitDirection z hz ∈ W := by
  constructor
  · rintro ⟨w, hw, he⟩
    subst z
    exact ⟨w.property, hw⟩
  · rintro ⟨hz, hw⟩
    exact ⟨⟨z, hz⟩, hw, rfl⟩

theorem directionCone_isOpen {W : Set Circle} (hW : IsOpen W) : IsOpen (directionCone W) := by
  have hc : Continuous (fun z : {z : ℂ // z ≠ 0} => unitDirection z.val z.property) :=
    continuous_fst.comp (homeomorphUnitSphereProd ℂ).continuous
  have ho : IsOpen {z : ℂ | z ≠ 0} := isOpen_compl_singleton
  exact ho.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hc)

/-- The true scalar normalization preserves BOTH cross signs. -/
theorem normalized_cross_sign (v : ℂ) (hv : v ≠ 0) (z : ℂ) (hz : z ≠ 0) :
    (0 < complexCross (‖v‖⁻¹ • v) (unitDirection z hz : ℂ) ↔ 0 < complexCross v z) ∧
      (complexCross (‖v‖⁻¹ • v) (unitDirection z hz : ℂ) < 0 ↔ complexCross v z < 0) := by
  have hvrep : ‖v‖ • (‖v‖⁻¹ • v) = v := by
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_smul]
  have he : cross (‖v‖ • (‖v‖⁻¹ • v)) (‖z‖ • (unitDirection z hz : ℂ)) =
      ‖v‖ * (‖z‖ * cross (‖v‖⁻¹ • v) (unitDirection z hz : ℂ)) :=
    (cross_smul_left ‖v‖ (‖v‖⁻¹ • v) (‖z‖ • (unitDirection z hz : ℂ))).trans
      (congrArg (fun x : ℝ => ‖v‖ * x)
        (cross_smul_right ‖z‖ (‖v‖⁻¹ • v) (unitDirection z hz : ℂ)))
  rw [hvrep, unitDirection_graph] at he
  have heq : complexCross v z = (‖v‖ * ‖z‖) *
      complexCross (‖v‖⁻¹ • v) (unitDirection z hz : ℂ) := by
    change cross v z = (‖v‖ * ‖z‖) * cross (‖v‖⁻¹ • v) (unitDirection z hz : ℂ)
    exact he.trans (mul_assoc _ _ _).symm
  have hp : 0 < ‖v‖ * ‖z‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hz)
  constructor
  · rw [heq, mul_pos_iff_of_pos_left hp]
  · rw [heq]
    constructor
    · exact mul_neg_of_pos_of_neg hp
    · intro h
      by_contra hn
      exact not_le_of_gt h (mul_nonneg hp.le (le_of_not_gt hn))

/-- Literal SAME quotient root-sector image, retaining every point map. -/
def rootSectorImage (Gamma : SurfaceGroup) (r : ℝ)
    (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) (p : Circle)
    (q0 q1 q2 : PuncturedAt p) (j : Fin 4) : Set (OrbitSurface Gamma) :=
  (projection Gamma ∘ diskLift r hB) ''
    (((↑) : ball (0 : ℂ) r → ℂ) ⁻¹' fourSectors p r q0 q1 q2 j)

theorem point_mem_rootSectorImage (Gamma : SurfaceGroup) (r : ℝ)
    (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1) (p : Circle)
    (q0 q1 q2 : PuncturedAt p) (j : Fin 4) (z : ℍ)
    (hz : klein z ∈ fourSectors p r q0 q1 q2 j) :
    projection Gamma z ∈ rootSectorImage Gamma r hB p q0 q1 q2 j := by
  obtain ⟨_, hr, _, _⟩ := (mem_radialSector_iff p r _ (klein z)).mp hz
  let w : ball (0 : ℂ) r := ⟨klein z, by simpa only [mem_ball, dist_zero_right] using hr⟩
  refine ⟨w, hz, congrArg (projection Gamma) (klein_injective ?_)⟩
  exact diskLift_klein r hB w

/-- Ray membership at an original radial point, with the SAME normalized
circle point. This is a point identity, not a side/sector assumption. -/
theorem radial_point_mem_ray (v : ℂ) (hv : v ≠ 0) (d : Circle)
    (hd : (d : ℂ) = ‖v‖⁻¹ • v) (u : ℝ) (hu : 0 ≤ u) :
    u • v ∈ positiveRay d := by
  refine ⟨u * ‖v‖, mul_nonneg hu (norm_nonneg _), ?_⟩
  rw [hd, smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), mul_one]

/-- The index predicted by the original side and actual terminal reversal. -/
def endSideIndex (j : Fin 4) (terminal positive : Bool) : Fin 4 :=
  if terminal then (if positive then j + 2 else j + 1) else (if positive then j - 1 else j)

theorem incoming_predecessor (j : Fin 4) : (j + 2) - 1 = j + 1 := by
  fin_cases j <;> decide


/-- The actual head/tail cut direction equals the original normalized dart.
Only literal vector identification is used, never a desired sector index. -/
theorem actual_cut_direction (a : PSL2) (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I)
    (s t : unitInterval) (hs : 0 < s) (ht : t < 1) (terminal : Bool) (d : Circle)
    (hd : (d : ℂ) = ‖radialVector (if terminal then a⁻¹ else a)‖⁻¹ •
      radialVector (if terminal then a⁻¹ else a)) :
    let g : PSL2 := if terminal then a⁻¹ else 1
    ∃ hz : klein (g • segment a (if terminal then t else s)) ≠ 0,
      unitDirection (klein (g • segment a (if terminal then t else s))) hz = d := by
  have hv : radialVector a ≠ 0 := fun he => hne (klein_injective (klein_root.trans he.symm))
  have hvi : radialVector a⁻¹ ≠ 0 := fun he =>
    inverse_mover hne (klein_injective (klein_root.trans he.symm))
  cases terminal
  · change (d : ℂ) = ‖radialVector a‖⁻¹ • radialVector a at hd
    change ∃ hz : klein ((1 : PSL2) • segment a s) ≠ 0,
      unitDirection (klein ((1 : PSL2) • segment a s)) hz = d
    simp only [one_smul]
    have hz : klein (segment a s) ≠ 0 := by
      rw [klein_segment]
      exact smul_ne_zero (ne_of_gt hs) hv
    refine ⟨hz, (mem_positiveRay_iff d _ hz).mp ?_⟩
    rw [klein_segment]
    exact radial_point_mem_ray _ hv d hd s s.property.1
  · change (d : ℂ) = ‖radialVector a⁻¹‖⁻¹ • radialVector a⁻¹ at hd
    obtain ⟨theta, hanti, _, h1, hgraph⟩ := exists_inverse_parameter a hne
    have htheta : 0 < theta t := by
      have h := hanti ht
      rwa [h1] at h
    have hK : klein (a⁻¹ • segment a t) = (theta t : ℝ) • radialVector a⁻¹ := by
      rw [← hgraph t, klein_segment]
    have hz : klein (a⁻¹ • segment a t) ≠ 0 := by
      rw [hK]
      exact smul_ne_zero (ne_of_gt htheta) hvi
    refine ⟨hz, (mem_positiveRay_iff d _ hz).mp ?_⟩
    rw [hK]
    exact radial_point_mem_ray _ hvi d hd (theta t) (theta t).property.1

/-- Every nonzero actual rectangle point has the calibrated head or incoming
normalized cross sign, through the genuine deck transition. -/
theorem rectangle_direction_side_iff (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) (hv : radialVector a ≠ 0) (s t eps : ℝ)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (terminal : Bool) (p : rectangle s t eps) (d : Circle)
    (hd : (d : ℂ) = ‖radialVector (if terminal then a⁻¹ else a)‖⁻¹ •
      radialVector (if terminal then a⁻¹ else a))
    (hz : klein ((if terminal then a⁻¹ else 1 : PSL2) •
      liftRectangle (radialVector a) hv s t eps hB p) ≠ 0) :
    let z := klein ((if terminal then a⁻¹ else 1 : PSL2) •
      liftRectangle (radialVector a) hv s t eps hB p)
    (0 < complexCross (d : ℂ) (unitDirection z hz : ℂ) ↔
      if terminal then p.val.2 < 0 else 0 < p.val.2) ∧
    (complexCross (d : ℂ) (unitDirection z hz : ℂ) < 0 ↔
      if terminal then 0 < p.val.2 else p.val.2 < 0) := by
  let L := liftRectangle (radialVector a) hv s t eps hB
  have hLK : klein (L p) = planeCoordinates (radialVector a) hv p.val :=
    liftRectangle_klein _ _ _ _ _ _ _
  cases terminal
  · change (d : ℂ) = ‖radialVector a‖⁻¹ • radialVector a at hd
    simp only [Bool.false_eq_true, ite_false, one_smul] at hz ⊢
    have hn := normalized_cross_sign (radialVector a) hv (klein (L p)) hz
    rw [← hd] at hn
    have hside := planeCoordinates_side (radialVector a) hv p.val.1 p.val.2
    rw [← hLK] at hside
    exact ⟨hn.1.trans hside.1, hn.2.trans hside.2⟩
  · change (d : ℂ) = ‖radialVector a⁻¹‖⁻¹ • radialVector a⁻¹ at hd
    have hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I := by
      intro he
      apply hv
      rw [radialVector, ← he, klein_root]
    have hvi : radialVector a⁻¹ ≠ 0 := fun he =>
      inverse_mover hne (klein_injective (klein_root.trans he.symm))
    have hn := normalized_cross_sign (radialVector a⁻¹) hvi (klein (a⁻¹ • L p)) hz
    rw [← hd] at hn
    have hside := rectangle_terminal_sides Gamma a ha hv s t eps hB p
    exact ⟨hn.1.trans hside.2.2, hn.2.trans hside.2.1⟩


/-- Actual half-band/WHOLE named-root-sector intersection arbitrarily near
its given original cut. Only literal vector/slot identification and actual
cut-point bounds are inputs; no desired overlap index is assumed. -/
theorem actual_named_corner_overlap (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) (hv : radialVector a ≠ 0)
    (s t : unitInterval) (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (eps : ℝ) (heps : 0 < eps)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (r : ℝ) (hrootB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1)
    (p0 : Circle) (q0 q1 q2 : PuncturedAt p0)
    (h01 : poleCoordinateHomeomorph p0 q0 < poleCoordinateHomeomorph p0 q1)
    (h12 : poleCoordinateHomeomorph p0 q1 < poleCoordinateHomeomorph p0 q2)
    (j : Fin 4) (terminal positive : Bool)
    (hslot : (orderedCirclePoints p0 q0 q1 q2 (if terminal then j + 2 else j) : ℂ) =
      ‖radialVector (if terminal then a⁻¹ else a)‖⁻¹ • radialVector (if terminal then a⁻¹ else a))
    (hcut : ‖klein ((if terminal then a⁻¹ else 1 : PSL2) •
      segment a (if terminal then t else s))‖ < r)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (hcorner : (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ O) :
    ∃ p : rectangle s t eps, p.val ∈ O ∧
      (if positive then 0 < p.val.2 else p.val.2 < 0) ∧
      projection Gamma (liftRectangle (radialVector a) hv s t eps hB p) ∈
        rootSectorImage Gamma r hrootB p0 q0 q1 q2 (endSideIndex j terminal positive) := by
  let g : PSL2 := if terminal then a⁻¹ else 1
  let k : Fin 4 := if terminal then j + 2 else j
  let d := orderedCirclePoints p0 q0 q1 q2 k
  have hg : g ∈ Gamma.val.group := by
    cases terminal
    · exact Gamma.val.group.one_mem
    · exact Gamma.val.group.inv_mem ha
  have hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I := by
    intro he
    apply hv
    rw [radialVector, ← he, klein_root]
  obtain ⟨hz0, hdir0⟩ := actual_cut_direction a hne s t hs ht terminal d hslot
  obtain ⟨W, hW, hWsign⟩ := exists_four_signed_arc_neighborhoods p0 q0 q1 q2 h01 h12
  let H : Set ℍ := (fun z => klein (g • z)) ⁻¹'
    (ball (0 : ℂ) r ∩ directionCone (W k))
  have hH : IsOpen H := (isOpen_ball.inter (directionCone_isOpen (hW k).1)).preimage
    (continuous_klein.comp (isometry_smul ℍ g).continuous)
  have hcutH : segment a (if terminal then t else s) ∈ H := by
    refine ⟨by simpa only [mem_ball, dist_zero_right] using hcut, ?_⟩
    exact (mem_directionCone_iff _ _).mpr ⟨hz0, by rw [hdir0]; exact (hW k).2⟩
  have hko : IsOpenMap klein :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.comp kleinHomeomorph.isOpenMap
  let E := planeCoordinates (radialVector a) hv
  let G := E ⁻¹' (klein '' H) ∩ O
  have hG : IsOpen G := ((hko H hH).preimage E.continuous).inter hO
  have hc : (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ G := by
    refine ⟨⟨segment a (if terminal then t else s), hcutH, ?_⟩, hcorner⟩
    rw [klein_segment]
    cases terminal <;> exact (planeCoordinates_zero _ _ _).symm
  obtain ⟨p, hpG, hpside, _⟩ := actual_half_corner_overlap Gamma a hv s t hst eps heps hB
    g hg r hrootB terminal positive hcut G hG hc
  let L := liftRectangle (radialVector a) hv s t eps hB
  have hLK : klein (L p) = E p.val := liftRectangle_klein _ _ _ _ _ _ _
  obtain ⟨z, hzH, hz⟩ := hpG.1
  have he : z = L p := klein_injective (hz.trans hLK.symm)
  have hLP : L p ∈ H := he ▸ hzH
  let zC := klein (g • L p)
  have hzR : ‖zC‖ < r := by simpa only [mem_ball, dist_zero_right] using hLP.1
  obtain ⟨hzC, hdirW⟩ := (mem_directionCone_iff (W k) zC).mp hLP.2
  have hclass := hWsign k (unitDirection zC hzC) hdirW
  have hside := rectangle_direction_side_iff Gamma a ha hv s t eps hB terminal p d hslot hzC
  have hArc : unitDirection zC hzC ∈ coordinateArc p0
      (fourIntervals (poleCoordinateHomeomorph p0 q0) (poleCoordinateHomeomorph p0 q1)
        (poleCoordinateHomeomorph p0 q2) (endSideIndex j terminal positive)) := by
    cases terminal <;> cases positive
    · exact hclass.2 (hside.2.mpr hpside)
    · exact hclass.1 (hside.1.mpr hpside)
    · have hm := hclass.1 (hside.1.mpr hpside)
      change unitDirection zC hzC ∈ coordinateArc p0
        (fourIntervals (poleCoordinateHomeomorph p0 q0) (poleCoordinateHomeomorph p0 q1)
          (poleCoordinateHomeomorph p0 q2) ((j + 2) - 1)) at hm
      rw [incoming_predecessor] at hm
      exact hm
    · exact hclass.2 (hside.2.mpr hpside)
  obtain ⟨hdirp, hcoord⟩ := (mem_coordinateArc_iff p0 _ _).mp hArc
  have hSect : zC ∈ fourSectors p0 r q0 q1 q2 (endSideIndex j terminal positive) :=
    (mem_radialSector_iff p0 r _ zC).mpr ⟨hzC, hzR, hdirp, hcoord⟩
  have hmem := point_mem_rootSectorImage Gamma r hrootB p0 q0 q1 q2
    (endSideIndex j terminal positive) (g • L p) hSect
  have hp := projection_smul Gamma ⟨g, hg⟩ (L p)
  change projection Gamma (g • L p) = projection Gamma (L p) at hp
  rw [hp] at hmem
  exact ⟨p, hpG.2, hpside, hmem⟩


/-- One normal producer retains ONE actual root disk/circle order and then
supplies BOTH original edges' actual named-sector germs. All slot identities,
cut bounds and whole parameter/side data are proved internally. -/
theorem exists_actual_named_edge_germs (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a)
    (U : Set (OrbitSurface Gamma)) (hU : IsOpen U)
    (hNU : (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ⊆ U) :
    ∃ r : ℝ, ∃ _hr : 0 < r, ∃ hrootB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1,
      ∃ x y z : NonpoleDart, ∃ ed : Fin 4 ≃ (Fin 2 × Bool),
      let p0 := dartCircle a hAlt (0, false)
      let q0 := nonpoleDartCircle a hAlt x
      let q1 := nonpoleDartCircle a hAlt y
      let q2 := nonpoleDartCircle a hAlt z
      let F0 := projection Gamma ∘ diskLift r hrootB
      let T0 := rootSectorImage Gamma r hrootB p0 q0 q1 q2
      (∀ j, orderedCirclePoints p0 q0 q1 q2 j = dartCircle a hAlt (ed j)) ∧
        (∀ j, ed (j + 2) = ((ed j).1, !(ed j).2)) ∧
        IsOpenEmbedding F0 ∧ range F0 ⊆ U ∧
        (∀ j, IsPathConnected (T0 j)) ∧ Pairwise (fun j k => Disjoint (T0 j) (T0 k)) ∧
        (⋃ j, T0 j) = range F0 \ (⋃ k : Fin 2, range (projectedSegment Gamma (a k))) ∧
        dartCoordinate a hAlt x < dartCoordinate a hAlt y ∧
        dartCoordinate a hAlt y < dartCoordinate a hAlt z ∧
        ∀ i : Fin 2, ∃ s t : unitInterval, 0 < s ∧ s < t ∧ t < 1 ∧
          ∃ hv : radialVector (a i) ≠ 0, ∃ eps : ℝ, 0 < eps ∧
          ∃ hB : ∀ p ∈ rectangle s t eps,
            planeCoordinates (radialVector (a i)) hv p ∈ ball (0 : ℂ) 1,
          let L := liftRectangle (radialVector (a i)) hv s t eps hB
          let F := projection Gamma ∘ L
          IsOpenEmbedding F ∧ range F ⊆ U ∧
            (∀ p, F p ∈ (⋃ k : Fin 2, range (projectedSegment Gamma (a k))) ↔ p.val.2 = 0) ∧
            IsPathConnected (F '' {p | 0 < p.val.2}) ∧ IsPathConnected (F '' {p | p.val.2 < 0}) ∧
            (∀ u, u ≤ s → projectedSegment Gamma (a i) u ∈ range F0) ∧
            (∀ u, t ≤ u → projectedSegment Gamma (a i) u ∈ range F0) ∧
            ∀ (terminal positive : Bool) (O : Set (ℝ × ℝ)), IsOpen O →
              (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ O →
              ∃ p : rectangle s t eps, p.val ∈ O ∧
                (if positive then 0 < p.val.2 else p.val.2 < 0) ∧
                F p ∈ T0 (endSideIndex (ed.symm (i, false)) terminal positive) := by
  have hroot : root Gamma ∈ U := hNU (mem_iUnion.mpr ⟨(0 : Fin 2), (0 : unitInterval), by
    change projection Gamma (segment (a 0) 0) = projection Gamma UpperHalfPlane.I
    rw [segment_zero]⟩)
  obtain ⟨r, hr, hrootB, x, y, z, hF0, hF0U, hT0, hTd, hTc, hxy, hyz, hlabels⟩ :=
    exists_actual_root_sectors Gamma a ha hf hAlt U hU hroot
  let p0 := dartCircle a hAlt (0, false)
  let q0 := nonpoleDartCircle a hAlt x
  let q1 := nonpoleDartCircle a hAlt y
  let q2 := nonpoleDartCircle a hAlt z
  have heExists : ∃ ed : Fin 4 ≃ (Fin 2 × Bool),
      (∀ j, orderedCirclePoints p0 q0 q1 q2 j = dartCircle a hAlt (ed j)) ∧
      (∀ j, ed (j + 2) = ((ed j).1, !(ed j).2)) := by
    rcases hlabels with h | h
    · refine ⟨fourDarts, ?_, fourDarts_opposite⟩
      intro j
      fin_cases j
      · rfl
      · change dartCircle a hAlt x.val = _
        rw [h.1]
        rfl
      · change dartCircle a hAlt y.val = _
        rw [h.2.1]
        rfl
      · change dartCircle a hAlt z.val = _
        rw [h.2.2]
        rfl
    · refine ⟨reversedFourDarts, ?_, reversedFourDarts_opposite⟩
      intro j
      fin_cases j
      · rfl
      · change dartCircle a hAlt x.val = _
        rw [h.1]
        rfl
      · change dartCircle a hAlt y.val = _
        rw [h.2.1]
        rfl
      · change dartCircle a hAlt z.val = _
        rw [h.2.2]
        rfl
  obtain ⟨ed, hePoints, heOpp⟩ := heExists
  refine ⟨r, hr, hrootB, x, y, z, ed, hePoints, heOpp, hF0, hF0U, hT0, hTd, hTc, hxy, hyz, ?_⟩
  intro i
  obtain ⟨theta, _, _, _, _, s, t, hs, hst, ht, hhead, htail, _, hsNorm, _, htNorm⟩ :=
    exists_actual_head_tail Gamma (a i) (ha i) (hf i) r hr hrootB
  obtain ⟨hv, eps, heps, hB, hF, hFU, _, hgraph, hpos, hneg, _⟩ :=
    exists_actual_edge_rectangle Gamma a hf hcross i s t hs hst ht U hU hNU
  refine ⟨s, t, hs, hst, ht, hv, eps, heps, hB, hF, hFU, hgraph, hpos, hneg, hhead, htail, ?_⟩
  intro terminal positive O hO hcorner
  let j := ed.symm (i, false)
  have hheadSlot : ed j = (i, false) := ed.apply_symm_apply _
  have htailSlot : ed (j + 2) = (i, true) := by
    rw [heOpp, hheadSlot]
    rfl
  have hslot : (orderedCirclePoints p0 q0 q1 q2 (if terminal then j + 2 else j) : ℂ) =
      ‖radialVector (if terminal then (a i)⁻¹ else a i)‖⁻¹ •
        radialVector (if terminal then (a i)⁻¹ else a i) := by
    cases terminal
    · have he := congrArg (fun d : Circle => (d : ℂ)) (hePoints j)
      rw [hheadSlot] at he
      exact he
    · have he := congrArg (fun d : Circle => (d : ℂ)) (hePoints (j + 2))
      rw [htailSlot] at he
      exact he
  have hcut : ‖klein ((if terminal then (a i)⁻¹ else 1 : PSL2) •
      segment (a i) (if terminal then t else s))‖ < r := by
    cases terminal
    · simpa only [Bool.false_eq_true, ite_false, one_smul] using hsNorm
    · exact htNorm
  exact actual_named_corner_overlap Gamma (a i) (ha i) hv s t hs hst ht eps heps hB
    r hrootB p0 q0 q1 q2 hxy hyz j terminal positive hslot hcut O hO hcorner

end WP.V5.Local.ConformalWitness.SectorIndices
