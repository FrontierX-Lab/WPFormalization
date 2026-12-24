import Papers.WP.Proof.Local.ConformalWitness.IntersectionCandidate.JordanCrossingParity
import Vendor.PlanarJordan.Schoenflies.JordanClosed
import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.ActualCrossing
import Papers.WP.Proof.Topology.Crosscut.UnitDiskCrossing
import Papers.WP.Proof.Geometry.HyperbolicWholeLoopLift
import Mathlib.Topology.IsLocalHomeomorph
import Papers.WP.Proof.Geometry.HyperbolicPeriodicCrossing
import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture
import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.InclusionCharts

noncomputable section JordanArcSideSwitch

/-! A continuous path with one actual transverse intersection approaches
the two endpoints from opposite Jordan sides. -/

set_option autoImplicit false

open Set _root_.Topology

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

/-- The two actual parameter intervals of the path lie in different open
sides when the path meets the separating curve just once transversely. -/
theorem opposite_sides_of_one_transverse_arc_intersection {X : Type} [TopologicalSpace X]
    {C U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hDisj : Disjoint U V)
    (hSides : Cᶜ = U ∪ V) (b : C(unitInterval, X)) (s : unitInterval)
    (hs : s ∈ Ioo (0 : unitInterval) 1)
    (hMeet : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∈ C ↔ t = s)
    (hUp : b s ∈ closure U) (hVp : b s ∈ closure V)
    (hc : CrossAt C (b '' Ioo (0 : unitInterval) 1) (b s)) :
    (MapsTo b (Ioo (0 : unitInterval) s) U ∧ MapsTo b (Ioo s 1) V) ∨
    (MapsTo b (Ioo (0 : unitInterval) s) V ∧ MapsTo b (Ioo s 1) U) := by
  let D := b '' Ioo (0 : unitInterval) 1
  let L := b '' Ioo (0 : unitInterval) s
  let R := b '' Ioo s (1 : unitInterval)
  have hL : IsPreconnected L := isPreconnected_Ioo.image _ b.continuous.continuousOn
  have hR : IsPreconnected R := isPreconnected_Ioo.image _ b.continuous.continuousOn
  have hL' : L ⊆ U ∪ V := by
    rw [← hSides]
    rintro _ ⟨t, ht, rfl⟩
    exact fun h => ht.2.ne ((hMeet t ⟨ht.1, ht.2.trans hs.2⟩).mp h)
  have hR' : R ⊆ U ∪ V := by
    rw [← hSides]
    rintro _ ⟨t, ht, rfl⟩
    exact fun h => ht.1.ne' ((hMeet t ⟨hs.1.trans ht.1, ht.2⟩).mp h)
  have hCover : D \ {b s} ⊆ L ∪ R := by
    rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
    have hts : t ≠ s := fun he => hne (he ▸ mem_singleton _)
    rcases lt_or_gt_of_ne hts with h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩
    · exact Or.inr ⟨t, ⟨h, ht.2⟩, rfl⟩
  obtain ⟨⟨u, hu, huD⟩, ⟨v, hv, hvD⟩⟩ :=
    crossAt_meets_both_sides hc hU hV hDisj hSides hUp hVp
  rcases hL.subset_or_subset hU hV hDisj hL' with hLU | hLV
  · rcases hR.subset_or_subset hU hV hDisj hR' with hRU | hRV
    · exact False.elim (Set.disjoint_left.mp hDisj ((union_subset hLU hRU) (hCover hvD)) hv)
    · exact Or.inl ⟨mapsTo_iff_image_subset.mpr hLU, mapsTo_iff_image_subset.mpr hRV⟩
  · rcases hR.subset_or_subset hU hV hDisj hR' with hRU | hRV
    · exact Or.inr ⟨mapsTo_iff_image_subset.mpr hLV, mapsTo_iff_image_subset.mpr hRU⟩
    · exact False.elim (Set.disjoint_left.mp hDisj hu ((union_subset hLV hRV) (hCover huD)))

end WP.V5.Local.ConformalWitness.IntersectionCandidate

open Metric Schoenflies

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

/-- A point on the retained circular boundary arc, away from the
interior crosscut, has a disk-side neighborhood inside the glued
Jordan curve. -/
theorem disk_side_near_retained_boundary
    (A P : Set Plane) (hJ : IsJordanCurve (A ∪ P)) (hP : IsClosed P)
    (hA : A ⊆ sphere (0 : Plane) 1)
    (hInside : inside (A ∪ P) ⊆ ball (0 : Plane) 1)
    (x : Plane) (hx : x ∈ A) (hxP : x ∉ P) :
    ∃ r > 0, ball x r ∩ ball (0 : Plane) 1 ⊆ inside (A ∪ P) := by
  have hSep := jordan_curve_theorem hJ
  obtain ⟨r, hr, hrP⟩ := Metric.isOpen_iff.mp hP.isOpen_compl x hxP
  let W := ball x r ∩ ball (0 : Plane) 1
  have hW := ((convex_ball x r).inter (convex_ball (0 : Plane) 1)).isPreconnected
  have hWOff : W ⊆ (A ∪ P)ᶜ := by
    rintro y ⟨hyx, hyD⟩ (hyA | hyP)
    · have hSphere := hA hyA
      rw [mem_ball, dist_zero_right] at hyD
      rw [mem_sphere, dist_zero_right] at hSphere
      exact hyD.ne hSphere
    · exact hrP hyx hyP
  have hxcl : x ∈ closure (inside (A ∪ P)) :=
    (IsRegionOf.inside (A ∪ P)).subset_closure hSep (Or.inl hx)
  obtain ⟨y, hyx, hyIn⟩ := mem_closure_iff.mp hxcl (ball x r) isOpen_ball (mem_ball_self hr)
  have hyW : y ∈ W := ⟨hyx, hInside hyIn⟩
  have hPart : W ⊆ inside (A ∪ P) ∪ outside (A ∪ P) := by
    intro z hz
    exact (inside_union_outside _).symm ▸ hWOff hz
  refine ⟨r, hr, ?_⟩
  rcases hW.subset_or_subset hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hPart with
    hi | ho
  · exact hi
  · exact (Set.disjoint_left.mp disjoint_inside_outside hyIn (ho hyW)).elim

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end JordanArcSideSwitch

noncomputable section GeodesicCrossingProjection

/-! Whole local trace equations are preserved from the original lifted
geodesic arcs through the actual local covering chart. -/

set_option autoImplicit false

open Set Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.V5.Local.ConformalWitness.RoseCrossing

/-- The local homeomorphism uses the entire prescribed image germs in its
chart source. -/
theorem crossAt_project_local_germs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsLocalHomeomorph q) (p : X) {C D : Set X} {A B : Set Y}
    (hc : CrossAt C D p) (O : Set X) (hO : IsOpen O) (hp : p ∈ O)
    (hGerm : ∀ x ∈ O, (q x ∈ A ↔ x ∈ C) ∧ (q x ∈ B ↔ x ∈ D)) :
    CrossAt A B (q p) := by
  obtain ⟨a, ha, hqa⟩ := hq p
  obtain ⟨e, he, he0, hE⟩ := hc
  let V := O ∩ (a.source ∩ e.source)
  have hV : IsOpen V := hO.inter (a.open_source.inter e.open_source)
  let z : V := ⟨p, hp, ha, he⟩
  let iA : V → a.source := inclusion fun _ hx => hx.2.1
  let iE : V → e.source := inclusion fun _ hx => hx.2.2
  have hiA : IsOpenEmbedding iA :=
    IsOpenEmbedding.inclusion _ (hV.preimage continuous_subtype_val)
  have hiE : IsOpenEmbedding iE :=
    IsOpenEmbedding.inclusion _ (hV.preimage continuous_subtype_val)
  let F : V → Y := fun x => q x.val
  let J : V → ℝ × ℝ := fun x => e x.val
  have hF : IsOpenEmbedding F := by
    have h : F = (a.source.domRestrict a) ∘ iA := by
      ext x
      exact congrFun hqa x.val
    rw [h]
    exact a.isOpenEmbedding_restrict.comp hiA
  have hJ : IsOpenEmbedding J := e.isOpenEmbedding_restrict.comp hiE
  have hGraph (x : V) : (F x ∈ A ↔ (J x).2 = 0) ∧ (F x ∈ B ↔ (J x).1 = 0) := by
    have hg := hGerm x.val x.property.1
    have hL := hE x.val x.property.2.2
    exact ⟨hg.1.trans hL.1, hg.2.trans hL.2⟩
  exact crossAt_of_open_coordinates F hF J hJ z he0 A B hGraph

/-- Pull a crossing through one actual covering sheet on which both
specified local trace equations hold. -/
theorem crossAt_lift_local_germs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : IsLocalHomeomorph q) (p : X) {C D : Set X} {A B : Set Y}
    (hc : CrossAt A B (q p)) (O : Set X) (hO : IsOpen O) (hp : p ∈ O)
    (hGerm : ∀ x ∈ O, (q x ∈ A ↔ x ∈ C) ∧ (q x ∈ B ↔ x ∈ D)) :
    CrossAt C D p := by
  obtain ⟨a, ha, hqa⟩ := hq p
  obtain ⟨e, he, he0, hE⟩ := hc
  let E := (a.trans e).restr O
  have hSource (x : X) : x ∈ E.source ↔ (x ∈ a.source ∧ q x ∈ e.source) ∧ x ∈ O := by
    simp only [E, OpenPartialHomeomorph.restr_source' _ _ hO, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage, ← hqa]
  have hMap (x : X) : E x = e (q x) := by
    change e (a x) = e (q x)
    rw [← hqa]
  refine ⟨E, (hSource p).mpr ⟨⟨ha, he⟩, hp⟩, ?_, ?_⟩
  · rw [hMap, he0]
  · intro x hx
    obtain ⟨⟨_, hxE⟩, hxO⟩ := (hSource x).mp hx
    rw [hMap]
    exact ⟨(hGerm x hxO).1.symm.trans (hE (q x) hxE).1,
      (hGerm x hxO).2.symm.trans (hE (q x) hxE).2⟩

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end GeodesicCrossingProjection

noncomputable section UnitDiskSingleCrossingEnds

/-! The converse to the unit-disk crosscut implication when the two
literal interior arcs meet transversely at exactly one point. -/

set_option autoImplicit false

open Set Metric Schoenflies _root_.Topology

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.Topology.DiskCrosscut WP.Topology.PlanarJordanBridge


/-- A single transverse interior crossing forces the two genuine
endpoint signs to be opposite. The first crosscut need only be a simple
continuous arc. -/
theorem unitDisk_single_crossing_alternates
    (a b : C(unitInterval, Plane)) (ha : Function.Injective a)
    (ha0 : a 0 = complexPlaneHomeomorph (-1)) (ha1 : a 1 = complexPlaneHomeomorph 1)
    (haint : ∀ t ∈ Ioo (0 : unitInterval) 1, a t ∈ ball (0 : Plane) 1)
    (hbint : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∈ ball (0 : Plane) 1)
    (hb0 : b 0 ∈ sphere (0 : Plane) 1) (hb1 : b 1 ∈ sphere (0 : Plane) 1)
    (hb0ne : (complexPlaneHomeomorph.symm (b 0)).im ≠ 0) (hb1ne : (complexPlaneHomeomorph.symm (b 1)).im ≠ 0)
    (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1)
    (hMeet : ∀ t ∈ Ioo (0 : unitInterval) 1, b t ∈ range a ↔ t = s)
    (hCross : CrossAt (range a) (b '' Ioo (0 : unitInterval) 1) (b s)) :
    (complexPlaneHomeomorph.symm (b 0)).im * (complexPlaneHomeomorph.symm (b 1)).im < 0 := by
  let C₀ : Set Plane := sphere 0 1
  let A := range (planePath upperSemicircle)
  let P := range a
  let J := A ∪ P
  let U := inside J
  let V := outside J
  have hA : IsArcBetween A (complexPlaneHomeomorph (-1)) (complexPlaneHomeomorph 1) := by
    simpa only [A, planePath_apply, upperSemicircle_zero, upperSemicircle_one] using
      range_isArcBetween (planePath upperSemicircle) (complexPlaneHomeomorph.injective.comp upperSemicircle_injective)
  have hP : IsArcBetween P (complexPlaneHomeomorph (-1)) (complexPlaneHomeomorph 1) := by
    simpa only [P, ha0, ha1] using range_isArcBetween a ha
  have hAC : A ⊆ C₀ := by
    rintro z ⟨t, rfl⟩
    change complexPlaneHomeomorph (upperSemicircle t) ∈ sphere (0 : Plane) 1
    simpa only [mem_sphere, dist_zero_right, complexPlane_norm] using upperSemicircle_norm t
  have hPC : P ∩ C₀ ⊆ {complexPlaneHomeomorph (-1), complexPlaneHomeomorph 1} := by
    rintro z ⟨⟨t, rfl⟩, hz⟩
    by_cases ht0 : t = 0
    · simp [ht0, ha0]
    by_cases ht1 : t = 1
    · simp [ht1, ha1]
    exact False.elim ((mem_ball.mp (haint t (unitInterval_interior_of_ne_endpoints ht0 ht1))).ne
      (mem_sphere.mp hz))
  have hPsub : P ⊆ C₀ ∪ inside C₀ := by
    rintro z ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · exact Or.inl (by simp [C₀, ht0, ha0, complexPlane_norm])
    by_cases ht1 : t = 1
    · exact Or.inl (by simp [C₀, ht1, ha1, complexPlane_norm])
    exact Or.inr (inside_unitSphere.symm ▸ haint t (unitInterval_interior_of_ne_endpoints ht0 ht1))
  have hJ : IsJordanCurve J := by
    apply isJordanCurve_union hA hP
    intro z hzA hzP
    simpa only [mem_insert_iff, mem_singleton_iff] using hPC ⟨hzP, hAC hzA⟩
  have hSep := jordan_curve_theorem hJ
  have hSep₀ := jordan_curve_theorem unitSphere_isJordan
  have hOut : outside C₀ ⊆ outside J := by
    have hoff : outside C₀ ⊆ Jᶜ := by
      rintro z hz (ha | hp)
      · exact hz.1 (hAC ha)
      · rcases hPsub hp with hC | hIn
        · exact hz.1 hC
        · exact disjoint_left.mp disjoint_inside_outside hIn hz
    intro z hz
    exact ⟨hoff hz, fun hbounded => hSep₀.not_isBounded_outside (hbounded.subset
      (hSep₀.isConnected_outside.isPreconnected.subset_connectedComponentIn hz hoff))⟩
  have hPairJ : IsRegionPair J (outside J) U := Or.inr ⟨rfl, rfl⟩
  have hPair₀ : IsRegionPair C₀ (inside C₀) (outside C₀) := Or.inl ⟨rfl, rfl⟩
  have hU : U ⊆ ball (0 : Plane) 1 := by
    rw [← inside_unitSphere]
    exact fun z hz => (cell_subset_region_diff hSep₀ hSep hPair₀ hPairJ hOut subset_union_right hz).1
  have hBoundary : closure U ∩ C₀ = A := by
    rw [closure_cell_inter_curve hSep₀ hSep (IsRegionOf.outside C₀) hPairJ hOut]
    ext z
    constructor
    · rintro ⟨h | h, hz⟩
      · exact h
      · have he := hPC ⟨h, hz⟩
        rcases he with rfl | h'
        · exact hA.left_mem
        · simpa only [mem_singleton_iff.mp h'] using hA.right_mem
    · exact fun hz => ⟨Or.inl hz, hAC hz⟩
  have hInsideEnds {t : unitInterval} {T : Set unitInterval}
      (ht : t ∈ closure T) (hC : b t ∈ C₀) (h : MapsTo b T U) : b t ∈ A :=
    hBoundary ▸ ⟨h.closure b.continuous ht, hC⟩
  have hOutsideEnds {t : unitInterval} {T : Set unitInterval}
      (ht : t ∈ closure T) (hC : b t ∈ C₀) (hIm : (complexPlaneHomeomorph.symm (b t)).im ≠ 0)
      (hT : T ⊆ Ioo (0 : unitInterval) 1) (h : MapsTo b T V) : b t ∉ A := by
    intro hA'
    have hn : b t ∉ P := by
      intro hin
      rcases hPC ⟨hin, hC⟩ with h0 | h1
      · exact hIm (by rw [h0, complexPlaneHomeomorph.symm_apply_apply]; simp)
      · exact hIm (by rw [mem_singleton_iff.mp h1, complexPlaneHomeomorph.symm_apply_apply]; simp)
    obtain ⟨r, hr, hBall⟩ := disk_side_near_retained_boundary A P hJ hP.isArc.isClosed
      hAC hU (b t) hA' hn
    have hcl : b t ∈ closure (b '' T) := (mapsTo_image b T).closure b.continuous ht
    obtain ⟨_, hw, ⟨v, hv, rfl⟩⟩ :=
      mem_closure_iff.mp hcl _ isOpen_ball (mem_ball_self hr)
    exact disjoint_left.mp disjoint_inside_outside (hBall ⟨hw, hbint v (hT hv)⟩) (h hv)
  have hUpper {z : Plane} (hz : z ∈ C₀) :
      z ∈ A ↔ 0 ≤ (complexPlaneHomeomorph.symm z).im := by
    have hn : ‖complexPlaneHomeomorph.symm z‖ = 1 := by
      rw [← complexPlane_norm, complexPlaneHomeomorph.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp hz
    change z ∈ range (planePath upperSemicircle) ↔ _
    constructor
    · rintro ⟨t, rfl⟩
      rw [planePath_apply, complexPlaneHomeomorph.symm_apply_apply, upperSemicircle_im]
      positivity
    · intro him
      obtain ⟨t, ht⟩ := (upperSemicircle_range ▸ ⟨hn, him⟩ : complexPlaneHomeomorph.symm z ∈ range upperSemicircle)
      exact ⟨t, (congrArg complexPlaneHomeomorph ht).trans (complexPlaneHomeomorph.apply_symm_apply z)⟩
  have hId : IsLocalHomeomorph (id : Plane → Plane) :=
    fun x => ⟨(Homeomorph.refl Plane).toOpenPartialHomeomorph, mem_univ x, rfl⟩
  have hJCross : CrossAt J (b '' Ioo (0 : unitInterval) 1) (b s) := by
    apply crossAt_project_local_germs (q := id) hId (b s) hCross (ball (0 : Plane) 1)
      isOpen_ball (hbint s hs)
    intro x hx
    refine ⟨⟨?_, Or.inr⟩, Iff.rfl⟩
    rintro (ha' | hp')
    · exact False.elim ((mem_ball.mp hx).ne (mem_sphere.mp (hAC ha')))
    · exact hp'
  have hJMeet (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
      b t ∈ J ↔ t = s := by
    constructor
    · rintro (ha' | hp')
      · exact False.elim ((mem_ball.mp (hbint t ht)).ne (mem_sphere.mp (hAC ha')))
      · exact (hMeet t ht).mp hp'
    · intro h
      exact Or.inr ((hMeet t ht).mpr h)
  have hsJ : b s ∈ J := (hJMeet s hs).mpr rfl
  have hsU := (IsRegionOf.inside J).subset_closure hSep hsJ
  have hsV := (IsRegionOf.outside J).subset_closure hSep hsJ
  have hB0 : (0 : unitInterval) ∈ closure (Ioo (0 : unitInterval) s) := by
    rw [closure_Ioo hs.1.ne]
    exact ⟨le_rfl, hs.1.le⟩
  have hB1 : (1 : unitInterval) ∈ closure (Ioo s (1 : unitInterval)) := by
    rw [closure_Ioo hs.2.ne]
    exact ⟨hs.2.le, le_rfl⟩
  have hT0 : Ioo (0 : unitInterval) s ⊆ Ioo (0 : unitInterval) 1 :=
    Ioo_subset_Ioo_right hs.2.le
  have hT1 : Ioo s (1 : unitInterval) ⊆ Ioo (0 : unitInterval) 1 :=
    Ioo_subset_Ioo_left hs.1.le
  rcases opposite_sides_of_one_transverse_arc_intersection hSep.isOpen_inside hSep.isOpen_outside
      disjoint_inside_outside (inside_union_outside J).symm b s hs hJMeet hsU hsV hJCross
    with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact mul_neg_of_pos_of_neg
      (lt_of_le_of_ne ((hUpper hb0).mp (hInsideEnds hB0 hb0 h0)) hb0ne.symm)
      (lt_of_not_ge ((hUpper hb1).not.mp (hOutsideEnds hB1 hb1 hb1ne hT1 h1)))
  · exact mul_neg_of_neg_of_pos
      (lt_of_not_ge ((hUpper hb0).not.mp (hOutsideEnds hB0 hb0 hb0ne hT0 h0)))
      (lt_of_le_of_ne ((hUpper hb1).mp (hInsideEnds hB1 hb1 h1)) hb1ne.symm)

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end UnitDiskSingleCrossingEnds

noncomputable section OriginalWholeLiftGerm

/-! Exact local germs of the original simple curves in their original
periodic covering lifts. -/

set_option autoImplicit false

open Set _root_.Topology WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FreeLoops

open WP.Topology.PeriodicPathLift

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The projection of the full old lift has the exact integer parameter
fibres inherited from the simple original circle. -/
theorem wholeLift_projection_eq_iff_integer (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0) (s t : ℝ) :
    OrbitSurface.projection Γ (wholeLift Γ F γ hEnd s) =
      OrbitSurface.projection Γ (wholeLift Γ F γ hEnd t) ↔ ∃ n : ℤ, s = t + n := by
  let π := OrbitSurface.projection Γ
  let T := deckHomeomorph Γ γ
  let G := wholeLift Γ F γ hEnd
  constructor
  · intro h
    change π (periodicExtension T F hEnd s) = π (periodicExtension T F hEnd t) at h
    rw [periodicExtension_projection T F hEnd π (OrbitSurface.projection_smul Γ γ),
      periodicExtension_projection T F hEnd π (OrbitSurface.projection_smul Γ γ)] at h
    change OrbitSurface.projection Γ (F (fractionParameter s)) =
      OrbitSurface.projection Γ (F (fractionParameter t)) at h
    rw [hF, hF] at h
    have hFrac := hf (fractionParameter_mem_Ico s) (fractionParameter_mem_Ico t) h
    have he : Int.fract s = Int.fract t := congrArg Subtype.val hFrac
    exact ⟨Int.floor s - Int.floor t, by
      rw [Int.cast_sub]
      linarith only [Int.floor_add_fract s, Int.floor_add_fract t, he]⟩
  · rintro ⟨n, rfl⟩
    change π (periodicExtension T F hEnd (t + n)) = π (G t)
    rw [periodicExtension_add_int T F hEnd t n]
    change π (((deckHomeomorph Γ γ) ^ n) (G t)) = π (G t)
    rw [← map_zpow]
    exact OrbitSurface.projection_smul Γ (γ ^ n) _

/-- Near any specified point of the actual lifted simple loop, the base
trace pulls back to that very lift in an open neighborhood. -/
theorem wholeLift_original_trace_germ [T2Space (OrbitSurface Γ)]
    (hπ : IsLocalHomeomorph (OrbitSurface.projection Γ))
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0) (t₀ : ℝ) :
    ∃ U : Set ℍ, IsOpen U ∧ wholeLift Γ F γ hEnd t₀ ∈ U ∧
      ∀ z ∈ U, OrbitSurface.projection Γ z ∈ f.trace ↔ z ∈ range (wholeLift Γ F γ hEnd) := by
  let π := OrbitSurface.projection Γ
  let G := wholeLift Γ F γ hEnd
  let x := G t₀
  obtain ⟨e, he, hqe⟩ := hπ x
  let I := Icc (t₀ - 1 / 2) (t₀ + 1 / 2)
  let bad := I ∩ (G ⁻¹' e.sourceᶜ)
  let K := (π ∘ G) '' bad
  have hBad : IsCompact bad :=
    isCompact_Icc.inter_right (e.open_source.isClosed_compl.preimage G.continuous)
  have hCont : Continuous (π ∘ G) := (OrbitSurface.continuous_projection Γ).comp G.continuous
  have hK : IsClosed K := (hBad.image hCont).isClosed
  have hUniq (t : ℝ) (ht : t ∈ I) (h : π (G t) = π (G t₀)) : t = t₀ := by
    obtain ⟨n, hn⟩ := (wholeLift_projection_eq_iff_integer Γ f hf F hF γ hEnd t t₀).mp h
    have hleft : (-1 : ℝ) < n := by linarith only [hn, ht.1]
    have hright : (n : ℝ) < 1 := by linarith only [hn, ht.2]
    have hleft' : (-1 : ℤ) < n := by exact_mod_cast hleft
    have hright' : n < (1 : ℤ) := by exact_mod_cast hright
    have hzero : n = 0 := by omega
    simpa [hzero] using hn
  have hX : π x ∉ K := by
    rintro ⟨t, ht, hqt⟩
    have ht₀ := hUniq t ht.1 hqt
    exact ht.2 (ht₀.symm ▸ he)
  let V := e.source \ π ⁻¹' K
  refine ⟨V, e.open_source.sdiff (hK.preimage (OrbitSurface.continuous_projection Γ)),
    ⟨he, hX⟩, ?_⟩
  intro z hz
  rw [← wholeLift_projected_trace Γ f F hF γ hEnd]
  constructor
  · rintro ⟨t, ht⟩
    let a := t₀ - 1 / 2
    let s := a + Int.fract (t - a)
    have hs : s ∈ I :=
      ⟨by dsimp [s, a]; linarith [Int.fract_nonneg (t - a)],
        by dsimp [s, a]; linarith [Int.fract_lt_one (t - a)]⟩
    have heq : π (G t) = π (G s) := by
      apply (wholeLift_projection_eq_iff_integer Γ f hf F hF γ hEnd t s).mpr
      exact ⟨Int.floor (t - a), by dsimp [s]; linarith [Int.floor_add_fract (t - a)]⟩
    have hz' : π (G s) = π z := heq.symm.trans ht
    have hG : G s ∈ e.source := by
      by_contra he'
      exact hz.2 ⟨s, ⟨hs, he'⟩, hz'⟩
    refine ⟨s, ?_⟩
    apply e.injOn hG hz.1
    simpa only [← hqe] using hz'
  · rintro ⟨t, rfl⟩
    exact mem_range_self t

end WP.Geometry.HyperbolicModel.FreeLoops

end OriginalWholeLiftGerm

noncomputable section OriginalPeriodicCrossingLift

/-! Whole crossings lifted through the original deck covering, with
the original paths and original translates. -/

set_option autoImplicit false

open Set _root_.Topology WP.External.ShortLoopStraighteningGeometry
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [T2Space (OrbitSurface Γ)]

/-- The original crossing on the orbit surface gives exactly the
specified local crossing in the lifted old curves. -/
theorem crossAt_original_wholeLifts
    (hπ : IsLocalHomeomorph (OrbitSurface.projection Γ))
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (b : Γ) (s t : ℝ)
    (h0 : wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t)
    (hc : CrossAt f.trace g.trace (OrbitSurface.projection Γ (wholeLift Γ F γ hEndF s))) :
    CrossAt (range (wholeLift Γ F γ hEndF))
      ((fun z : ℍ => (b : SL(2, ℝ)) • z) '' range (wholeLift Γ H δ hEndH))
      (wholeLift Γ F γ hEndF s) := by
  let G := wholeLift Γ F γ hEndF
  let K := wholeLift Γ H δ hEndH
  let p := G s
  let B : ℍ ≃ₜ ℍ := Homeomorph.smul (b : SL(2, ℝ))
  obtain ⟨U, hU, hp, hUeq⟩ := wholeLift_original_trace_germ Γ hπ f hf F hF γ hEndF s
  obtain ⟨V, hV, ht, hVeq⟩ := wholeLift_original_trace_germ Γ hπ g hg H hH δ hEndH t
  refine crossAt_lift_local_germs hπ p hc (U ∩ B.symm ⁻¹' V)
    (hU.inter (hV.preimage B.symm.continuous)) ⟨hp, ?_⟩ ?_
  · change B.symm p ∈ V
    have h : p = B (K t) := h0
    rw [h, B.symm_apply_apply]
    exact ht
  · intro z hz
    refine ⟨hUeq z hz.1, ?_⟩
    have hw : OrbitSurface.projection Γ (B.symm z) = OrbitSurface.projection Γ z :=
      OrbitSurface.projection_smul Γ b⁻¹ z
    rw [← hw, hVeq (B.symm z) hz.2]
    change B.symm z ∈ range K ↔ z ∈ B '' range K
    constructor
    · exact fun h => ⟨B.symm z, h, B.apply_symm_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      rwa [B.symm_apply_apply]

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end OriginalPeriodicCrossingLift

noncomputable section ActualPeriodicCrossingEnds

/-! Exactly one original transverse lifted intersection identifies the
actual ideal endpoint signs in the same Cayley disk. -/

set_option autoImplicit false

open Set Metric Filter _root_.Topology Schoenflies
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicBoundary

open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Topology.LineDiskCompactification WP.Topology.DiskCrosscut WP.Topology.PlanarJordanBridge
open WP.V5.Local.ConformalWitness.IntersectionCandidate WP.V5.Local.ConformalWitness.ActualCrossing

/-- The real hyperbolic branch data, original lifts, and actual same-plane
crossing imply alternating ideal endpoints. -/
theorem periodic_lifts_alternate_of_single_crossing (A B P : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (G H : C(ℝ, ℍ)) (hG : ∀ t, G (t + 1) = A • G t)
    (hH : ∀ t, H (t + 1) = B • H t)
    (hGi : Function.Injective G) (hHi : Function.Injective H)
    (x : ℍ)
    (hMeet : range G ∩ (fun y : ℍ => P • y) '' range H = {x})
    (hCross : CrossAt (range G) ((fun y : ℍ => P • y) '' range H) x)
    (h0ne : (axisCurve ((conjugator A hA)⁻¹ * P * conjugator B hB) 0).im ≠ 0)
    (h1ne : (axisCurve ((conjugator A hA)⁻¹ * P * conjugator B hB) 1).im ≠ 0) :
    (axisCurve ((conjugator A hA)⁻¹ * P * conjugator B hB) 0).im *
      (axisCurve ((conjugator A hA)⁻¹ * P * conjugator B hB) 1).im < 0 := by
  let e := complexPlaneHomeomorph
  let S := (conjugator A hA)⁻¹
  let Q := S * P * conjugator B hB
  let g := periodicDiskCurve A hA G 1
  let h := periodicDiskCurve B hB H Q
  let T : ℍ → Plane := fun z => e (cayley (S • z))
  have hT : IsOpenEmbedding T := e.isOpenEmbedding.comp
    ((isOpen_ball.isOpenEmbedding_subtypeVal.comp cayleyHomeomorph.isOpenEmbedding).comp
      (Homeomorph.smul S).isOpenEmbedding)
  have hTG (t : ℝ) : T (G t) = e (g t) := by
    simp only [T, g, periodicDiskCurve, normalizedCurve, one_smul, S] <;> rfl
  have hTH (t : ℝ) : T (P • H t) = e (h t) := by
    change e (cayley (S • (P • H t))) = e (h t)
    rw [← mul_smul, ← periodicDiskCurve_change_frame B hB H (S * P)]
  have hgbot : Tendsto g atBot (𝓝 (-1 : ℂ)) := by
    simpa only [g, axisCurve_identity, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      mul_zero, Complex.ofReal_zero, zero_sub] using periodicDiskCurve_atBot A hA G 1 hG
  have hgtop : Tendsto g atTop (𝓝 (1 : ℂ)) := by
    have h' := periodicDiskCurve_atTop A hA G 1 hG
    norm_num [axisCurve_identity] at h'
    exact h'
  let a := intervalCurve g hgbot hgtop
  have ha : Function.Injective a := intervalCurve_injective g hgbot hgtop
    (periodicDiskCurve_norm_lt_one A hA G 1) (periodicDiskCurve_injective A hA G 1 hGi)
  let L := axisCurve Q 0
  let R := axisCurve Q 1
  have hbot : Tendsto h atBot (𝓝 L) := periodicDiskCurve_atBot B hB H Q hH
  have htop : Tendsto h atTop (𝓝 R) := periodicDiskCurve_atTop B hB H Q hH
  let b := intervalCurveBetween h L R hbot htop
  let a' := planePath a
  let b' := planePath b
  let I : Set unitInterval := Ioo 0 1
  have haIn : ∀ t ∈ I, a' t ∈ ball (0 : Plane) 1 := by
    intro t ht
    rw [mem_ball, dist_zero_right, planePath_apply, complexPlane_norm]
    exact (intervalCurve_norm_lt_iff g hgbot hgtop
      (periodicDiskCurve_norm_lt_one A hA G 1) t).mpr ht
  have hbIn : ∀ t ∈ I, b' t ∈ ball (0 : Plane) 1 := by
    intro t ht
    rw [mem_ball, dist_zero_right, planePath_apply, complexPlane_norm,
      intervalCurveBetween_on_interior h L R hbot htop t ht]
    exact periodicDiskCurve_norm_lt_one B hB H Q _
  have haRange : a' '' I = T '' range G := by
    change (fun t : unitInterval => e (a t)) '' I = T '' range G
    rw [← image_image e a I, show a '' I = range g from intervalCurve_interior_image g hgbot hgtop]
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨G t, mem_range_self t, hTG t⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨g t, mem_range_self t, (hTG t).symm⟩
  have hbRange : b' '' I = T '' ((fun y : ℍ => P • y) '' range H) := by
    change (fun t : unitInterval => e (b t)) '' I = T '' ((fun y : ℍ => P • y) '' range H)
    rw [← image_image e b I, show b '' I = range h from intervalCurveBetween_interior_image h L R hbot htop]
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨P • H t, ⟨H t, mem_range_self t, rfl⟩, hTH t⟩
    · rintro ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨h t, mem_range_self t, (hTH t).symm⟩
  have hbInj : InjOn b' I := by
    intro s hs t ht he
    have heq := e.injective he
    change b s = b t at heq
    rw [intervalCurveBetween_on_interior h L R hbot htop s hs,
      intervalCurveBetween_on_interior h L R hbot htop t ht] at heq
    exact Subtype.ext (lineParameter_injOn (show s.val ∈ Ioo (0 : ℝ) 1 from hs)
      (show t.val ∈ Ioo (0 : ℝ) 1 from ht)
      (periodicDiskCurve_injective B hB H Q hHi heq))
  have hx : x ∈ range G ∩ (fun y : ℍ => P • y) '' range H :=
    hMeet.symm ▸ mem_singleton x
  obtain ⟨s, hs, hsx⟩ : T x ∈ b' '' I := hbRange.symm ▸ mem_image_of_mem T hx.2
  have hCross' := crossAt_openEmbedding T hT _ _ x hCross
  rw [← haRange, ← hbRange, ← hsx] at hCross'
  have ha0 : a' 0 = e (-1) := by simp [a', a, e]
  have ha1 : a' 1 = e 1 := by simp [a', a, e]
  have haG (z : Plane) (hz : z ∈ ball (0 : Plane) 1) :
      z ∈ range a' ↔ z ∈ a' '' I := by
    constructor
    · rintro ⟨t, rfl⟩
      have h0 : t ≠ 0 := by
        intro h0
        rw [h0, ha0, mem_ball, dist_zero_right, complexPlane_norm, norm_neg, norm_one] at hz
        exact lt_irrefl _ hz
      have h1 : t ≠ 1 := by
        intro h1
        rw [h1, ha1, mem_ball, dist_zero_right, complexPlane_norm, norm_one] at hz
        exact lt_irrefl _ hz
      exact ⟨t, unitInterval_interior_of_ne_endpoints h0 h1, rfl⟩
    · rintro ⟨t, _, rfl⟩
      exact mem_range_self t
  have hDisk : IsLocalHomeomorph (id : Plane → Plane) :=
    fun w => ⟨(Homeomorph.refl Plane).toOpenPartialHomeomorph, mem_univ w, rfl⟩
  have hCross'' : CrossAt (range a') (b' '' I) (b' s) := by
    apply crossAt_project_local_germs (q := id) hDisk (b' s) hCross'
      (ball (0 : Plane) 1) isOpen_ball (hbIn s hs)
    exact fun z hz => ⟨haG z hz, Iff.rfl⟩
  have hBoth : (a' '' I) ∩ (b' '' I) = {T x} := by
    rw [haRange, hbRange, ← image_inter hT.injective, hMeet, image_singleton]
  have hMeet' (t : unitInterval) (ht : t ∈ I) : b' t ∈ range a' ↔ t = s := by
    constructor
    · intro h
      have hNew : b' t ∈ (a' '' I) ∩ (b' '' I) := ⟨(haG _ (hbIn t ht)).mp h, ⟨t, ht, rfl⟩⟩
      have hp := mem_singleton_iff.mp (hBoth ▸ hNew)
      exact hbInj ht hs (hp.trans hsx.symm)
    · intro h
      rw [h]
      exact (haG _ (hbIn s hs)).mpr (hsx.symm ▸ haRange.symm ▸ mem_image_of_mem T hx.1)
  have hb0 : b' 0 = e L := by simp [b', b, e]
  have hb1 : b' 1 = e R := by simp [b', b, e]
  have hNormL : ‖L‖ = 1 := axisCurve_norm_eq_one_of_endpoint Q 0 (Or.inl rfl)
  have hNormR : ‖R‖ = 1 := axisCurve_norm_eq_one_of_endpoint Q 1 (Or.inr rfl)
  have hb0' : b' 0 ∈ sphere (0 : Plane) 1 := by
    rw [hb0, mem_sphere, dist_zero_right, complexPlane_norm, hNormL]
  have hb1' : b' 1 ∈ sphere (0 : Plane) 1 := by
    rw [hb1, mem_sphere, dist_zero_right, complexPlane_norm, hNormR]
  have res := unitDisk_single_crossing_alternates a' b' (e.injective.comp ha)
    ha0 ha1 haIn hbIn hb0' hb1'
    (by rw [hb0, e.symm_apply_apply]; exact h0ne)
    (by rw [hb1, e.symm_apply_apply]; exact h1ne) s hs hMeet' hCross''
  simpa only [hb0, hb1, e, Homeomorph.symm_apply_apply, L, R, Q, S] using res

end WP.Geometry.HyperbolicBoundary

end ActualPeriodicCrossingEnds

noncomputable section CyclicOldCrossingParity

/-! The original two lifts in one genuine cyclic cover cannot give a
single transverse crossing. -/

set_option autoImplicit false

open Set _root_.Topology
open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology.SimpleLoopPrimitive
open WP.V5.Local.ConformalWitness.ActualCrossing

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

private theorem mapLoop_trace {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (q : C(X, Y)) (f : ClosedLoop X) : (mapLoop q f).trace = q '' f.trace :=
  Set.range_comp q f.map

private theorem simple_projectedLoop_trace_injOn {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (q : C(X, Y)) (f : ClosedLoop X) (hf : (mapLoop q f).Simple) :
    InjOn q f.trace := by
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ h
  have h' : (mapLoop q f).map (normalizeEndpoint s) =
      (mapLoop q f).map (normalizeEndpoint t) := by
    rw [map_normalizeEndpoint, map_normalizeEndpoint]
    exact h
  have hst := hf (normalizeEndpoint_mem s) (normalizeEndpoint_mem t) h'
  rw [← map_normalizeEndpoint f s, ← map_normalizeEndpoint f t, hst]

private theorem compact_trace_projected_germ {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] (q : X → Y) (hq : IsLocalHomeomorph q)
    (C : Set X) (hC : IsCompact C) (hinj : InjOn q C) (p : X) (hp : p ∈ C) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, q x ∈ q '' C ↔ x ∈ C := by
  obtain ⟨e, he, hqe⟩ := hq p
  let K := q '' (C \ e.source)
  have hK : IsClosed K := ((hC.inter_right e.open_source.isClosed_compl).image hq.continuous).isClosed
  have hpK : q p ∉ K := by
    rintro ⟨x, hx, hqx⟩
    exact hx.2 (hinj hx.1 hp hqx ▸ he)
  refine ⟨e.source \ q ⁻¹' K, e.open_source.sdiff (hK.preimage hq.continuous),
    ⟨he, hpK⟩, ?_⟩
  intro x hx
  constructor
  · rintro ⟨z, hz, hqz⟩
    have hz' : z ∈ e.source := by
      by_contra hn
      exact hx.2 ⟨z, ⟨hz, hn⟩, hqz⟩
    have heq : z = x := e.injOn hz' hx.1 (by rw [← hqe]; exact hqz)
    exact heq ▸ hz
  · exact mem_image_of_mem q

/-- If two original simple projected loops have a common lift point and
their covering is a local homeomorphism, their projected single crossing
lifts to a single crossing of those very loops. -/
theorem singleCrossing_of_projected_loops_with_common_lift {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (q : C(X, Y)) (hq : IsLocalHomeomorph q) (f g : ClosedLoop X)
    (hf : (mapLoop q f).Simple) (hg : (mapLoop q g).Simple)
    (p : X) (hp : p ∈ f.trace ∩ g.trace) (h : SingleCrossing (mapLoop q f) (mapLoop q g)) :
    SingleCrossing f g := by
  have hfTrace : (mapLoop q f).trace = q '' f.trace := mapLoop_trace q f
  have hgTrace : (mapLoop q g).trace = q '' g.trace := mapLoop_trace q g
  have hfq := simple_projectedLoop_trace_injOn q f hf
  have hgq := simple_projectedLoop_trace_injOn q g hg
  obtain ⟨a, ha, hac⟩ := h
  rw [hfTrace, hgTrace] at ha hac
  have hpa : q p = a := mem_singleton_iff.mp (ha ▸
    ⟨mem_image_of_mem q hp.1, mem_image_of_mem q hp.2⟩)
  have hInt : f.trace ∩ g.trace = {p} := by
    ext x
    constructor
    · intro hx
      have hxa : q x = a := mem_singleton_iff.mp (ha ▸
        ⟨mem_image_of_mem q hx.1, mem_image_of_mem q hx.2⟩)
      exact mem_singleton_iff.mpr (hfq hx.1 hp.1 (hxa.trans hpa.symm))
    · rintro rfl
      exact hp
  obtain ⟨U, hU, hpU, hEqU⟩ := compact_trace_projected_germ q hq f.trace
    (isCompact_range f.map.continuous) hfq p hp.1
  obtain ⟨V, hV, hpV, hEqV⟩ := compact_trace_projected_germ q hq g.trace
    (isCompact_range g.map.continuous) hgq p hp.2
  refine ⟨p, hInt, crossAt_lift_local_germs hq p (hpa.symm ▸ hac)
    (U ∩ V) (hU.inter hV) ⟨hpU, hpV⟩ ?_⟩
  exact fun x hx => ⟨hEqU x hx.1, hEqV x hx.2⟩

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates

/-- The actual hyperbolic cyclic quotient is a punctured plane. Two old
curves in that cover with a common point cannot project to a single
transverse crossing if their projected loops are simple. -/
theorem no_single_crossing_of_hyperbolic_cyclic_lifts
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    [T2Space (OrbitSurface Γ)] (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (f g : ClosedLoop (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ)))))
    (p : OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ)))) (hp : p ∈ f.trace ∩ g.trace) :
    let q := SubgroupLoops.inclusion (Subgroup.zpowers (γ : SL(2, ℝ))) Γ
      (Subgroup.zpowers_le.mpr γ.property)
    (mapLoop q f).Simple → (mapLoop q g).Simple → ¬ SingleCrossing (mapLoop q f) (mapLoop q g) := by
  intro q hf hg h
  have hq : IsLocalHomeomorph q :=
    WP.V5.Stage1.CyclicFrontier.inclusion_isLocalHomeomorph _ _ _
  have h₂ : SingleCrossing f g := singleCrossing_of_projected_loops_with_common_lift q hq f g hf hg p hp h
  let P := quotientPuncture γ hγ
  let E : C(OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))), ℂ) :=
    ⟨Subtype.val ∘ P, continuous_subtype_val.comp P.continuous⟩
  have hE : IsOpenEmbedding E :=
    (isOpen_ne : IsOpen {z : ℂ | z ≠ 0}).isOpenEmbedding_subtypeVal.comp P.isOpenEmbedding
  have hf' : (mapLoop E f).Simple := by
    intro a ha b hb he
    exact hf ha hb (congrArg q (hE.injective he))
  have hg' : (mapLoop E g).Simple := by
    intro a ha b hb he
    exact hg ha hb (congrArg q (hE.injective he))
  obtain ⟨x, hx, hCross⟩ := h₂
  obtain ⟨hInt, hC⟩ := singleCrossing_image E hE f.trace g.trace x hx hCross
  exact planar_simple_loops_not_single_crossing _ _ hf' hg'
    ⟨E x, by simpa only [mapLoop_trace] using hInt, by simpa only [mapLoop_trace] using hC⟩

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end CyclicOldCrossingParity

noncomputable section CyclicOriginalLiftParity

/-! The actual cyclic subgroup contains both endpoint actions precisely
where the aligned generators agree up to orientation. -/

set_option autoImplicit false

open Set _root_.Topology WP.External.ShortLoopStraighteningGeometry
open WP.Topology.PeriodicPathLift WP.Topology.SimpleLoopPrimitive
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.IntersectionCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- An actual lifted crossing of the old loops rules out identification of
the chosen two cyclic actions, in either orientation. -/
theorem original_lift_crossing_not_aligned
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (hcross : SingleCrossing f g)
    (F H : C(unitInterval, ℍ))
    (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (hH : ∀ t, OrbitSurface.projection Γ (H t) = g.map t)
    (γ δ b : Γ) (hEndF : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hEndH : H 1 = (δ : SL(2, ℝ)) • H 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (s t : ℝ) (h0 : wholeLift Γ F γ hEndF s = (b : SL(2, ℝ)) • wholeLift Γ H δ hEndH t) :
    ¬ (b * δ * b⁻¹ = γ ∨ b * δ * b⁻¹ = γ⁻¹) := by
  intro hAligned
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let k : K := ⟨(γ : SL(2, ℝ)), Subgroup.mem_zpowers (γ : SL(2, ℝ))⟩
  let η : Γ := b * δ * b⁻¹
  have hη : (η : SL(2, ℝ)) ∈ K := by
    rcases hAligned with h | h
    · rw [show η = γ from h]
      exact k.property
    · rw [show η = γ⁻¹ from h]
      exact K.inv_mem k.property
  let l : K := ⟨η, hη⟩
  let B : ℍ ≃ₜ ℍ := Homeomorph.smul (b : SL(2, ℝ))
  let H' : C(unitInterval, ℍ) := ⟨fun u => B (H u), B.continuous.comp H.continuous⟩
  have hEndH' : H' 1 = (l : SL(2, ℝ)) • H' 0 := by
    change (b : SL(2, ℝ)) • H 1 = (↑η : SL(2, ℝ)) • ((b : SL(2, ℝ)) • H 0)
    rw [hEndH]
    simp only [η, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
  let f' := SubgroupLoops.projectedLoop K F k hEndF
  let g' := SubgroupLoops.projectedLoop K H' l hEndH'
  let q := SubgroupLoops.inclusion K Γ hK
  have hf' : mapLoop q f' = f := mapLoop_eq_of_pointwise f' q f hF
  have hg' : mapLoop q g' = g := by
    apply mapLoop_eq_of_pointwise
    intro u
    change OrbitSurface.projection Γ ((b : SL(2, ℝ)) • H u) = g.map u
    exact (OrbitSurface.projection_smul Γ b (H u)).trans (hH u)
  let p := OrbitSurface.projection K (wholeLift Γ F γ hEndF s)
  have hKs (z : ℍ) : OrbitSurface.projection K ((deckHomeomorph Γ γ) z) =
      OrbitSurface.projection K z := OrbitSurface.projection_smul K k z
  have hKt (z : ℍ) : OrbitSurface.projection K (B ((deckHomeomorph Γ δ) z)) =
      OrbitSurface.projection K (B z) := by
    change OrbitSurface.projection K ((b : SL(2, ℝ)) • ((δ : SL(2, ℝ)) • z)) =
      OrbitSurface.projection K ((b : SL(2, ℝ)) • z)
    have he := OrbitSurface.projection_smul K l ((b : SL(2, ℝ)) • z)
    change OrbitSurface.projection K ((η : SL(2, ℝ)) • ((b : SL(2, ℝ)) • z)) =
      OrbitSurface.projection K ((b : SL(2, ℝ)) • z) at he
    simpa only [η, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul] using he
  have hp : p ∈ f'.trace ∩ g'.trace := by
    constructor
    · refine ⟨fractionParameter s, ?_⟩
      exact (periodicExtension_projection (deckHomeomorph Γ γ) F hEndF
        (OrbitSurface.projection K) hKs s).symm
    · refine ⟨fractionParameter t, ?_⟩
      exact (periodicExtension_projection (deckHomeomorph Γ δ) H hEndH
        (OrbitSurface.projection K ∘ B) hKt t).symm.trans
        (congrArg (OrbitSurface.projection K) h0).symm
  exact no_single_crossing_of_hyperbolic_cyclic_lifts Γ γ hγ f' g' p hp
    (hf'.symm ▸ hf) (hg'.symm ▸ hg) (hf'.symm ▸ hg'.symm ▸ hcross)

end WP.V5.Local.ConformalWitness.IntersectionCandidate

end CyclicOriginalLiftParity
