import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalPeriodicCutPair

/-! Refine an annular meridian cap at a genuine extra original contact. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Filter Function Set Topology Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem closedRegion_interior (C : Set Plane) (hC : IsJordanCurve C) :
    interior (closedRegion C) = inside C := by
  have h := jordan_curve_theorem hC
  refine Subset.antisymm ?_ (interior_maximal subset_union_right h.isOpen_inside)
  intro x hx
  rcases interior_subset hx with hFront | hInside
  · have hOut : x ∈ closure (outside C) := frontier_subset_closure (h.frontier_outside.symm ▸ hFront)
    obtain ⟨y, hyO, hyI⟩ := mem_closure_iff.mp hOut (interior (closedRegion C)) isOpen_interior hx
    exact False.elim (by
      rcases interior_subset hyO with hyC | hyJ
      · exact outside_subset_compl hyI hyC
      · exact disjoint_left.mp disjoint_inside_outside hyJ hyI)
  · exact hInside

private theorem isCrosscut_of_meridian_interval {C : Set Plane} (hC : IsJordanCurve C)
    (q : ℝ → Plane) (hInj : Injective q) {u v : ℝ} (huv : u < v)
    (hU : q u ∈ C) (hV : q v ∈ C) (hInside : MapsTo q (Ioo u v) (inside C))
    (hSegment : q '' Icc u v = segment ℝ (q u) (q v)) :
    IsCrosscut C (q '' Icc u v) (q u) (q v) := by
  have hEnds : q u ≠ q v := fun h => huv.ne (hInj h)
  refine ⟨hC, hSegment.symm ▸ isArcBetween_segment hEnds,
    hSegment.symm ▸ isPolygonal_segment (q u) (q v), hU, hV, ?_⟩
  rintro y ⟨⟨s, hs, rfl⟩, hy⟩
  have hsU : u < s := lt_of_le_of_ne hs.1 (fun h => hy (Or.inl (congrArg q h.symm)))
  have hsV : s < v := lt_of_le_of_ne hs.2 (fun h => hy (Or.inr (congrArg q h)))
  exact hInside ⟨hsU, hsV⟩

private theorem reverse_meridian_crosscut {C P : Set Plane} {p q : Plane}
    (h : IsCrosscut C P p q) : IsCrosscut C P q p :=
  ⟨h.curve, h.arc.reverse, h.polygonal, h.right_mem, h.left_mem,
    by simpa only [pair_comm] using h.sdiff_subset⟩

/-- The interiors exchanged by a genuine annular cut are locally on the
same side of its original arc. When that arc has a further meridian
contact, its incident interior chord selects a strict original-time
subcap and places that contact at the new endpoint. -/
theorem exists_strict_original_subcap_at_meridian_contact
    (f : ℝ → Plane) (hf : Continuous f) (hPeriod : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1))
    (q : ℝ → Plane) (hq : Continuous q) (hInj : Injective q)
    (hSegment : ∀ a b : ℝ, a ≤ b → q '' Icc a b = segment ℝ (q a) (q b))
    {a b u v : ℝ} (hab : a < b) (hShort : b < a + 1) :
    let A := f '' Icc a b
    let P := q '' Icc u v
    let J := A ∪ P
    IsCrosscut (range f) P (f a) (f b) →
    (∀ r : ℝ, (∃ x ≤ r, q x ∉ closedRegion J) ∧ (∃ y ≥ r, q y ∉ closedRegion J)) →
    (∀ r ∈ Icc u v, ∀ᶠ t in 𝓝 r, q t ∉ inside J) →
    ∀ {x t : ℝ}, x ∈ Ioo a b → q t = f x →
      (∃ ε > 0, MapsTo q (Ioo (t - ε) t) (inside (range f)) ∨
        MapsTo q (Ioo t (t + ε)) (inside (range f))) →
      ∃ c d l r : ℝ, a < c ∧ c < d ∧ d < b ∧ l < r ∧ (x = c ∨ x = d) ∧
        ((q l = f c ∧ q r = f d) ∨ (q l = f d ∧ q r = f c)) ∧
        IsCrosscut (range f) (q '' Icc l r) (f c) (f d) ∧
        IsJordanCurve (f '' Icc c d ∪ q '' Icc l r) ∧
        closedRegion (f '' Icc c d ∪ q '' Icc l r) ⊆ closedRegion J := by
  let A := f '' Icc a b
  let P := q '' Icc u v
  let J := A ∪ P
  change IsCrosscut (range f) P (f a) (f b) →
    (∀ r : ℝ, (∃ x ≤ r, q x ∉ closedRegion J) ∧ (∃ y ≥ r, q y ∉ closedRegion J)) →
    (∀ r ∈ Icc u v, ∀ᶠ t in 𝓝 r, q t ∉ inside J) → _
  intro hCut hEscape hAvoidChord x t hx ht hEntry
  have hPair := original_periodic_meridian_cutPair f hf hPeriod hSimple hab hShort
  have hJ : IsJordanCurve J := hCut.isJordanCurve_union hPair
  have hKClosed := isClosed_union_inside (jordan_curve_theorem hJ)
  have hKInt := closedRegion_interior J hJ
  have hIn := original_periodic_curve_injOn_short f hPeriod hSimple hShort
  have hxA : f x ∈ A := mem_image_of_mem f (Ioo_subset_Icc_self hx)
  have hxEnds : f x ∉ ({f a, f b} : Set Plane) := by
    rintro (h | h)
    · exact hx.1.ne (hIn (Ioo_subset_Icc_self hx) ⟨le_rfl, hab.le⟩ h).symm
    · exact hx.2.ne (hIn (Ioo_subset_Icc_self hx) ⟨hab.le, le_rfl⟩ h)
  have htF : q t ∈ frontier (closedRegion J) := by
    rw [ht]
    refine ⟨subset_closure (Or.inl (Or.inl hxA)), ?_⟩
    rw [hKInt]
    exact fun hi => inside_subset_compl hi (Or.inl hxA)
  have hLoc := hq.continuousAt.eventually (meridian_cap_inside_agrees_near_outer_arc hCut hPair
    (show q t ∈ A \ {f a, f b} from ht.symm ▸ ⟨hxA, hxEnds⟩))
  obtain ⟨δ, hδ, hLoc⟩ := Metric.mem_nhds_iff.mp hLoc
  have hLoc' (y : ℝ) (hy : |y - t| < δ) : q y ∈ inside J ↔ q y ∈ inside (range f) :=
    hLoc (by simpa only [Metric.mem_ball, Real.dist_eq] using hy)
  obtain ⟨ε, hε, hSide⟩ := hEntry
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hEntry' : MapsTo q (Ioo (t - η) t) (interior (closedRegion J)) ∨
      MapsTo q (Ioo t (t + η)) (interior (closedRegion J)) := by
    rcases hSide with hs | hs
    · left
      intro y hy
      have hδ' := min_le_right ε δ
      have hε' := min_le_left ε δ
      rw [hKInt]
      apply (hLoc' y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).mpr
      exact hs ⟨by linarith [hy.1], hy.2⟩
    · right
      intro y hy
      have hδ' := min_le_right ε δ
      have hε' := min_le_left ε δ
      rw [hKInt]
      apply (hLoc' y (abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)).mpr
      exact hs ⟨hy.1, by linarith [hy.2]⟩
  obtain ⟨l, r, hlr, hEnd, hlF, hrF, hInside, _⟩ :=
    exists_meridian_interior_component_incident_to_contact hKClosed q hq htF hEscape ⟨η, hη, hEntry'⟩
  have hNear : Icc l r ⊆ closure (q ⁻¹' interior (closedRegion J)) :=
    (closure_Ioo hlr.ne).symm.subset.trans (closure_mono hInside)
  have hNewAvoid {y : ℝ} (hy : y ∈ Icc l r) : q y ∉ P := by
    rintro ⟨s, hs, hqeq⟩
    have hys : s = y := hInj hqeq
    subst s
    have hAvoid := hAvoidChord y hs
    have hN : (q ⁻¹' interior (closedRegion J))ᶜ ∈ 𝓝 y := by
      rw [hKInt]
      exact hAvoid
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff_nhds.mp (hNear hy) _ hN
    exact hw1 hw2
  have hOriginalPoint {y : ℝ} (hy : y ∈ Icc l r) (hFront : q y ∈ frontier (closedRegion J)) :
      ∃ z ∈ Ioo a b, f z = q y := by
    have hyA : q y ∈ A := by
      rcases hKClosed.frontier_subset hFront with (hA | hP) | hJ
      · exact hA
      · exact False.elim (hNewAvoid hy hP)
      · exact False.elim (hFront.2 (hKInt.symm ▸ hJ))
    obtain ⟨z, hz, he⟩ := hyA
    have ha : a < z := lt_of_le_of_ne hz.1 (fun heq => hNewAvoid hy ((heq ▸ he) ▸ hCut.arc.left_mem))
    have hb : z < b := lt_of_le_of_ne hz.2 (fun heq => hNewAvoid hy ((heq ▸ he) ▸ hCut.arc.right_mem))
    exact ⟨z,⟨ha,hb⟩,he⟩
  obtain ⟨m, hm, hem⟩ := hOriginalPoint ⟨le_rfl,hlr.le⟩ hlF
  obtain ⟨n, hn, hen⟩ := hOriginalPoint ⟨hlr.le,le_rfl⟩ hrF
  have hmn : m ≠ n := fun h => hlr.ne (hInj (hem.symm.trans (h ▸ hen)))
  have hMark : x = m ∨ x = n := by
    rcases hEnd with h | h
    · exact Or.inl (hIn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hm) (ht.symm.trans (h ▸ hem).symm))
    · exact Or.inr (hIn (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hn) (ht.symm.trans (h ▸ hen).symm))
  let Q := q '' Icc l r
  have hInnerJ : MapsTo q (Ioo l r) (inside J) := by rwa [← hKInt]
  have hInnerC : MapsTo q (Ioo l r) (inside (range f)) := by
    intro y hy
    have hInsideJ := hInnerJ hy
    exact (hCut.side_subset (fun _ h => jordan_curve_theorem h) hPair hInsideJ).1
  have hCapCut : IsCrosscut J Q (f m) (f n) := by
    rw [hem,hen]
    exact isCrosscut_of_meridian_interval hJ q hInj hlr
      (Or.inl (hem ▸ mem_image_of_mem f (Ioo_subset_Icc_self hm)))
      (Or.inl (hen ▸ mem_image_of_mem f (Ioo_subset_Icc_self hn))) hInnerJ (hSegment l r hlr.le)
  have hNewCut : IsCrosscut (range f) Q (f m) (f n) := by
    rw [hem, hen]
    exact isCrosscut_of_meridian_interval hCut.curve q hInj hlr ⟨m,hem⟩ ⟨n,hen⟩
      hInnerC (hSegment l r hlr.le)
  have hOldMeet : A ∩ P = {f a, f b} := by
    apply Subset.antisymm
    · intro y hy
      by_contra he
      exact inside_subset_compl (hCut.sdiff_subset ⟨hy.2,he⟩) (hPair.fst_subset hy.1)
    · rintro _ (rfl | rfl)
      · exact ⟨mem_image_of_mem f ⟨le_rfl,hab.le⟩,hCut.arc.left_mem⟩
      · exact ⟨mem_image_of_mem f ⟨hab.le,le_rfl⟩,hCut.arc.right_mem⟩
  rcases hmn.lt_or_gt with h | h
  · have hSub := original_periodic_subcap_of_nested_meridian f hf hm.1 h hn.2 hIn P Q hCut.arc hOldMeet hCapCut
    exact ⟨m,n,l,r,hm.1,h,hn.2,hlr,hMark,Or.inl ⟨hem.symm,hen.symm⟩,hNewCut,hSub.1,hSub.2⟩
  · have hSub := original_periodic_subcap_of_nested_meridian f hf hn.1 h hm.2 hIn P Q hCut.arc hOldMeet (reverse_meridian_crosscut hCapCut)
    exact ⟨n,m,l,r,hn.1,h,hm.2,hlr,hMark.symm,Or.inr ⟨hem.symm,hen.symm⟩,(reverse_meridian_crosscut hNewCut),hSub.1,hSub.2⟩

/-- Crossing the original rendered Jordan boundary puts the two local
sides of its physical meridian in the inside and the open exterior. -/
def MeridianSwitchesOriginalJordan (q : ℝ → Plane) (C : Set Plane) : Prop :=
  ∀ t : ℝ, q t ∈ C → ∃ ε > 0,
    ((MapsTo q (Ioo (t - ε) t) (inside C) ∧ MapsTo q (Ioo t (t + ε)) (closedRegion C)ᶜ) ∨
      (MapsTo q (Ioo t (t + ε)) (inside C) ∧ MapsTo q (Ioo (t - ε) t) (closedRegion C)ᶜ))

/-- The old physical chord cannot be approached by entering the cap
along the same meridian, including at either transverse endpoint. -/
theorem physical_meridian_avoids_cap_interior_near_its_chord
    {C A B : Set Plane} (q : ℝ → Plane) (hInj : Injective q) (hSwitch : MeridianSwitchesOriginalJordan q C)
    {u v : ℝ} (huv : u < v) {p p' : Plane}
    (hFoot : (q u = p ∧ q v = p') ∨ (q u = p' ∧ q v = p))
    (hCut : IsCrosscut C (q '' Icc u v) p p') (hPair : IsCutPair C p p' A B) :
    ∀ w ∈ Icc u v, ∀ᶠ y in 𝓝 w, q y ∉ inside (A ∪ (q '' Icc u v)) := by
  let P := q '' Icc u v
  let J := A ∪ P
  have hEnds : ({q u, q v} : Set Plane) = {p, p'} := by
    rcases hFoot with h | h
    · rw [h.1,h.2]
    · rw [h.1,h.2,pair_comm]
  have hUC : q u ∈ C := by
    rcases hFoot with h | h
    · rw [h.1]; exact hCut.left_mem
    · rw [h.1]; exact hCut.right_mem
  have hVC : q v ∈ C := by
    rcases hFoot with h | h
    · rw [h.2]; exact hCut.right_mem
    · rw [h.2]; exact hCut.left_mem
  have hChordInside : MapsTo q (Ioo u v) (inside C) := by
    intro w hw
    refine hCut.sdiff_subset ⟨mem_image_of_mem q (Ioo_subset_Icc_self hw), ?_⟩
    rw [←hEnds]
    rintro (h | h)
    · exact hw.1.ne (hInj h).symm
    · exact hw.2.ne (hInj h)
  have hAwayChord {y : ℝ} (hy : y ∈ Icc u v) : q y ∉ inside J :=
    fun h => inside_subset_compl h (Or.inr (mem_image_of_mem q hy))
  have hAwayExterior {y : ℝ} (hy : q y ∉ closedRegion C) : q y ∉ inside J :=
    fun h => hy (Or.inr ((hCut.side_subset (fun _ h' => jordan_curve_theorem h') hPair h).1))
  obtain ⟨ε, hε, hUSide⟩ := hSwitch u hUC
  have hUOutside : MapsTo q (Ioo (u - ε) u) (closedRegion C)ᶜ := by
    rcases hUSide with h | h
    · let d := min ε (v-u) / 2
      have hd : 0 < d := half_pos (lt_min hε (sub_pos.mpr huv))
      have hε' := min_le_left ε (v-u)
      have hv' := min_le_right ε (v-u)
      have h1 : u+d ∈ Ioo u (u+ε) := ⟨by linarith, by dsimp [d]; linarith⟩
      have h2 : u+d ∈ Ioo u v := ⟨h1.1, by dsimp [d]; linarith⟩
      exact False.elim (h.2 h1 (Or.inr (hChordInside h2)))
    · exact h.2
  obtain ⟨δ, hδ, hVSide⟩ := hSwitch v hVC
  have hVOutside : MapsTo q (Ioo v (v + δ)) (closedRegion C)ᶜ := by
    rcases hVSide with h | h
    · exact h.2
    · let d := min δ (v-u) / 2
      have hd : 0 < d := half_pos (lt_min hδ (sub_pos.mpr huv))
      have hδ' := min_le_left δ (v-u)
      have hv' := min_le_right δ (v-u)
      have h1 : v-d ∈ Ioo (v-δ) v := ⟨by dsimp [d]; linarith, by linarith⟩
      have h2 : v-d ∈ Ioo u v := ⟨by dsimp [d]; linarith, h1.2⟩
      exact False.elim (h.2 h1 (Or.inr (hChordInside h2)))
  intro w hw
  rcases lt_or_eq_of_le hw.1 with hlu | rfl
  · rcases lt_or_eq_of_le hw.2 with hru | rfl
    · filter_upwards [isOpen_Ioo.mem_nhds (show w∈Ioo u v from ⟨hlu,hru⟩)] with y hy
      exact hAwayChord (Ioo_subset_Icc_self hy)
    · filter_upwards [isOpen_Ioo.mem_nhds (show w∈Ioo u (w+δ) from ⟨hlu, by linarith⟩)] with y hy
      rcases le_or_gt y w with h | h
      · exact hAwayChord ⟨hy.1.le,h⟩
      · exact hAwayExterior (hVOutside ⟨h,hy.2⟩)
  · filter_upwards [isOpen_Ioo.mem_nhds (show u∈Ioo (u-ε) v from ⟨by linarith,huv⟩)] with y hy
    rcases le_or_gt u y with h | h
    · exact hAwayChord ⟨h,hy.2.le⟩
    · exact hAwayExterior (hUOutside ⟨hy.1,h⟩)

/-- A physical annular meridian cap with finitely many original angular
contacts contains a clean cap with genuine original lifted times.
Its retained open arc and open meridian chord have no contour returns. -/
theorem exists_clean_original_cap_of_transverse_annular_meridian
    (f : ℝ → Plane) (hf : Continuous f) (hPeriod : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (q : ℝ → Plane) (hq : Continuous q) (hInj : Injective q)
    (hSegment : ∀ a b : ℝ, a ≤ b → q '' Icc a b = segment ℝ (q a) (q b))
    (hSwitch : MeridianSwitchesOriginalJordan q (range f))
    {a b u v : ℝ} (hab : a < b) (hShort : b < a + 1) (huv : u < v)
    (hFoot : (q u = f a ∧ q v = f b) ∨ (q u = f b ∧ q v = f a))
    (hCut : IsCrosscut (range f) (q '' Icc u v) (f a) (f b))
    (hEscape : ∀ r : ℝ, (∃ x ≤ r, q x ∉ closedRegion (f '' Icc a b ∪ (q '' Icc u v))) ∧
      (∃ y ≥ r, q y ∉ closedRegion (f '' Icc a b ∪ (q '' Icc u v))))
    (hFinite : (Ioo a b ∩ f ⁻¹' range q).Finite) :
    ∃ c d l r : ℝ, a ≤ c ∧ c < d ∧ d ≤ b ∧ l < r ∧
      ((q l = f c ∧ q r = f d) ∨ (q l = f d ∧ q r = f c)) ∧
      IsCrosscut (range f) (q '' Icc l r) (f c) (f d) ∧
      IsJordanCurve (f '' Icc c d ∪ (q '' Icc l r)) ∧
      closedRegion (f '' Icc c d ∪ (q '' Icc l r)) ⊆ closedRegion (f '' Icc a b ∪ (q '' Icc u v)) ∧
      Disjoint (Ioo c d) (f ⁻¹' range q) ∧ Disjoint (q '' Ioo l r) (range f) := by
  classical
  let E := f ⁻¹' range q
  let K := closedRegion (f '' Icc a b ∪ (q '' Icc u v))
  let Fits (c d l r : ℝ) := a ≤ c ∧ c < d ∧ d ≤ b ∧ l < r ∧
    ((q l = f c ∧ q r = f d) ∨ (q l = f d ∧ q r = f c)) ∧
    IsCrosscut (range f) (q '' Icc l r) (f c) (f d) ∧
    closedRegion (f '' Icc c d ∪ (q '' Icc l r)) ⊆ K
  let admissible (n : ℕ) := ∃ c d l r : ℝ, Fits c d l r ∧ (Ioo c d ∩ E).ncard = n
  have hExists : ∃ n, admissible n :=
    ⟨_,a,b,u,v,⟨le_rfl,hab,le_rfl,huv,hFoot,hCut,Subset.rfl⟩,rfl⟩
  obtain ⟨c,d,l,r,⟨hac,hcd,hdb,hlr,hEnds,hCr,hK⟩,hCount⟩ := Nat.find_spec hExists
  have hShort' : d < c + 1 := (hdb.trans_lt hShort).trans_le (by linarith)
  have hPair := original_periodic_meridian_cutPair f hf hPeriod hSimple hcd hShort'
  have hNoArc : Disjoint (Ioo c d) E := by
    apply disjoint_left.mpr
    intro x hx hE
    have hxE := hE
    obtain ⟨t,ht⟩ := hE
    have htC : q t ∈ range f := ⟨x,ht.symm⟩
    obtain ⟨ε,hε,hSides⟩ := hSwitch t htC
    have hEnter : ∃ ε > 0, MapsTo q (Ioo (t - ε) t) (inside (range f)) ∨
        MapsTo q (Ioo t (t + ε)) (inside (range f)) := by
      refine ⟨ε,hε,?_⟩
      exact hSides.imp And.left And.left
    have hChord := physical_meridian_avoids_cap_interior_near_its_chord q hInj hSwitch hlr hEnds hCr hPair
    have hEsc w : (∃ x ≤ w, q x ∉ closedRegion (f '' Icc c d ∪ (q '' Icc l r))) ∧
        (∃ y ≥ w, q y ∉ closedRegion (f '' Icc c d ∪ (q '' Icc l r))) := by
      obtain ⟨⟨y,hy,hY⟩,⟨z,hz,hZ⟩⟩ := hEscape w
      exact ⟨⟨y,hy,fun h => hY (hK h)⟩,⟨z,hz,fun h => hZ (hK h)⟩⟩
    obtain ⟨e,g,s,t,hce,heg,hgd,hst,hMark,hFeet,hNewCut,_,hSub⟩ :=
      exists_strict_original_subcap_at_meridian_contact f hf hPeriod hSimple q hq hInj hSegment
        hcd hShort' hCr hEsc hChord hx ht hEnter
    have hInc : Ioo e g ∩ E ⊆ Ioo c d ∩ E := inter_subset_inter_left E (Ioo_subset_Ioo hce.le hgd.le)
    have hLost : x ∉ Ioo e g ∩ E := by
      intro h
      rcases hMark with h' | h'
      · exact h.1.1.ne h'.symm
      · exact h.1.2.ne h'
    have hStrict : Ioo e g ∩ E ⊂ Ioo c d ∩ E :=
      (ssubset_iff_of_subset hInc).mpr ⟨x,⟨hx,hxE⟩,hLost⟩
    have hFin : (Ioo c d ∩ E).Finite := hFinite.subset (inter_subset_inter_left E (Ioo_subset_Ioo hac hdb))
    have hSmaller : (Ioo e g ∩ E).ncard < (Ioo c d ∩ E).ncard := ncard_lt_ncard hStrict hFin
    have hFits : Fits e g s t := ⟨hac.trans hce.le,heg,hgd.le.trans hdb,hst,hFeet,hNewCut,hSub.trans hK⟩
    have hMin := Nat.find_min' hExists (show admissible (Ioo e g ∩ E).ncard from ⟨e,g,s,t,hFits,rfl⟩)
    exact (not_le_of_gt (hCount ▸ hSmaller)) hMin
  have hNoChord : Disjoint (q '' Ioo l r) (range f) := by
    apply disjoint_left.mpr
    rintro _ ⟨t,ht,rfl⟩ htC
    have hFeet : ({q l,q r} : Set Plane) = {f c,f d} := by
      rcases hEnds with h | h
      · rw [h.1,h.2]
      · rw [h.1,h.2,pair_comm]
    have hNot : q t ∉ ({q l,q r} : Set Plane) := by
      rintro (he | he)
      · exact ht.1.ne (hInj he).symm
      · exact ht.2.ne (hInj he)
    rw [hFeet] at hNot
    exact inside_subset_compl (hCr.sdiff_subset ⟨mem_image_of_mem q (Ioo_subset_Icc_self ht),hNot⟩) htC
  exact ⟨c,d,l,r,hac,hcd,hdb,hlr,hEnds,hCr,hCr.isJordanCurve_union hPair,hK,hNoArc,hNoChord⟩


private theorem chronological_contact_after (f : ℝ → Plane) (hP : Periodic f 1)
    (a b : ℝ) (hne : f a ≠ f b) : ∃ c : ℝ, a < c ∧ c < a + 1 ∧ f c = f b := by
  let c := a + Int.fract (b - a)
  have hEq : c = b - ((⌊b - a⌋ : ℤ) : ℝ) * 1 := by
    dsimp only [c, Int.fract]
    ring
  have hf : f c = f b := hEq.symm ▸ hP.sub_int_mul_eq (⌊b - a⌋) (x := b)
  have hPos : 0 < Int.fract (b - a) := by
    apply lt_of_le_of_ne (Int.fract_nonneg _)
    intro he
    have hc : c = a := by simp [c, ← he]
    exact hne (hc ▸ hf)
  exact ⟨c,by dsimp [c]; linarith,by dsimp [c]; linarith [Int.fract_lt_one (b-a)],hf⟩

private theorem finite_periodic_meridian_contacts_on_bounded_interval
    (f q : ℝ → Plane) (hp : Periodic f 1)
    (hFinite : (Ico (0 : ℝ) 1 ∩ f ⁻¹' range q).Finite) (a b : ℝ) :
    (Ioo a b ∩ f ⁻¹' range q).Finite := by
  let E := Ico (0 : ℝ) 1 ∩ f ⁻¹' range q
  let S : Finset ℤ := Finset.Icc (⌊a⌋) (⌊b⌋)
  have hBig : (⋃ n ∈ S, (fun t : ℝ => t + (n : ℝ)) '' E).Finite :=
    S.finite_toSet.biUnion fun n _ => hFinite.image fun t => t + (n : ℝ)
  apply hBig.subset
  rintro x ⟨hx, hQ⟩
  have hFloor : ⌊x⌋ ∈ S := Finset.mem_Icc.mpr ⟨Int.floor_mono hx.1.le, Int.floor_mono hx.2.le⟩
  have hFract : f (Int.fract x) = f x := by
    simpa only [Int.fract, mul_one] using hp.sub_int_mul_eq (⌊x⌋) (x := x)
  have hE : Int.fract x ∈ E := ⟨⟨Int.fract_nonneg _,Int.fract_lt_one _⟩, by
    change f (Int.fract x) ∈ range q
    rwa [hFract]⟩
  exact mem_iUnion.mpr ⟨⌊x⌋,mem_iUnion.mpr ⟨hFloor,Int.fract x,hE,Int.fract_add_floor x⟩⟩

/-- An actual uppermost and earlier physical meridian contact give the
original chronological clean cap entirely inside the rendered compact
annular shell and clear of the inner closed carrier. -/
theorem exists_clean_original_cap_of_rendered_annular_return
    (f : ℝ → Plane) (hf : Continuous f) (hPeriod : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (hC : IsJordanCurve (range f))
    (inner : Set Plane) (hClosed : IsClosed inner) (hConnected : IsPreconnected inner)
    (hNest : inner ⊆ inside (range f))
    (q : ℝ → Plane) (hq : Continuous q) (hInj : Injective q)
    (hSegment : ∀ a b : ℝ, a ≤ b → q '' Icc a b = segment ℝ (q a) (q b))
    (hSwitch : MeridianSwitchesOriginalJordan q (range f))
    {u v : ℝ} (huv : u < v) (hu : q u ∈ range f) (hv : q v ∈ range f)
    (hAvoid : ∀ t ≥ u, q t ∉ inner) (hAbove : ∀ t > v, q t ∉ range f)
    (hTails : ∀ r : ℝ,
      (∃ x ≤ r, q x ∉ closedRegion (range f) \ interior inner) ∧
      (∃ y ≥ r, q y ∉ closedRegion (range f) \ interior inner))
    (hFinite : (Ico (0 : ℝ) 1 ∩ f ⁻¹' range q).Finite) :
    ∃ a b l r : ℝ, a < b ∧ b < a + 1 ∧ l < r ∧
      ((q l = f a ∧ q r = f b) ∨ (q l = f b ∧ q r = f a)) ∧
      IsCrosscut (range f) (q '' Icc l r) (f a) (f b) ∧
      IsJordanCurve (f '' Icc a b ∪ (q '' Icc l r)) ∧
      closedRegion (f '' Icc a b ∪ (q '' Icc l r)) ⊆ closedRegion (range f) \ inner ∧
      Disjoint (Ioo a b) (f ⁻¹' range q) ∧ Disjoint (q '' Ioo l r) (range f) := by
  let K := closedRegion (range f) \ interior inner
  have hClosedOuter := isClosed_union_inside (jordan_curve_theorem hC)
  have hK : IsClosed K := hClosedOuter.sdiff isOpen_interior
  have hUpper : ∀ t > v, q t ∉ frontier K := by
    intro t ht h
    rcases (hK.frontier_subset h).1 with hC' | hI
    · exact hAbove t ht hC'
    · have hO : IsOpen (inside (range f) \ inner) :=
        (jordan_curve_theorem hC).isOpen_inside.sdiff hClosed
      have hSub : inside (range f) \ inner ⊆ K :=
        fun _ hp => ⟨Or.inr hp.1,fun he => hp.2 (interior_subset he)⟩
      exact h.2 (interior_maximal hSub hO ⟨hI,hAvoid t (huv.trans ht).le⟩)
  have hEscape : (∃ w ≤ u, q w ∉ K) ∧ (∃ w > v, q w ∉ K) := by
    obtain ⟨w,hw,hwK⟩ := (hTails (v+1)).2
    exact ⟨(hTails u).1,⟨w,by linarith,hwK⟩⟩
  have hEntry : ∃ ε > 0, MapsTo q (Ioo (v-ε) v) (interior K) ∨
      MapsTo q (Ioo v (v+ε)) (interior K) := by
    have hO : IsOpen (inside (range f) \ inner) :=
      (jordan_curve_theorem hC).isOpen_inside.sdiff hClosed
    have hSub : inside (range f) \ inner ⊆ K :=
      fun _ hp => ⟨Or.inr hp.1,fun he => hp.2 (interior_subset he)⟩
    have hLift : inside (range f) \ inner ⊆ interior K := interior_maximal hSub hO
    obtain ⟨ε,hε,hSide⟩ := hSwitch v hv
    let η := min ε ((v-u)/2)
    have hη : 0 < η := lt_min hε (half_pos (sub_pos.mpr huv))
    have hε' : η ≤ ε := min_le_left _ _
    have huv' : η ≤ (v-u)/2 := min_le_right _ _
    refine ⟨η,hη,?_⟩
    rcases hSide with h | h
    · exact Or.inl (fun t ht => hLift ⟨h.1 ⟨by linarith [ht.1],ht.2⟩,
        hAvoid t (by linarith [ht.1])⟩)
    · exact Or.inr (fun t ht => hLift ⟨h.1 ⟨ht.1,by linarith [ht.2]⟩,hAvoid t (huv.trans ht.1).le⟩)
  obtain ⟨w,hw,hwC,hwI,hwAvoid⟩ := exists_rendered_meridian_crosscut_branch (range f) inner hC hClosed
    q hq huv hu hv hAvoid hUpper hEscape hEntry
  obtain ⟨x,hx⟩ := hwC
  obtain ⟨y,hy⟩ := hv
  have hne : f x ≠ f y := fun he => hw.2.ne (hInj (hx.symm.trans (he.trans hy)))
  obtain ⟨z,hxz,hShort,hz⟩ := chronological_contact_after f hPeriod x y hne
  have hz' : f z = q v := hz.trans hy
  let P := q '' Icc w v
  have hCut : IsCrosscut (range f) P (f x) (f z) := by
    rw [hx,hz']
    exact isCrosscut_of_meridian_interval hC q hInj hw.2 ⟨x,hx⟩ ⟨y,hy⟩ hwI (hSegment w v hw.2.le)
  have hIn : inner ⊆ inside (range f) \ P := fun _ h => ⟨hNest h,fun hP => disjoint_left.mp hwAvoid hP h⟩
  obtain ⟨a,b,hab,hShort',hTimes,_,hAnnular⟩ := exists_annular_cap_with_original_periodic_times f hf hPeriod
    hSimple hxz hShort P inner hCut hConnected hIn
  have hInit : IsCrosscut (range f) P (f a) (f b) ∧
      ((q w = f a ∧ q v = f b) ∨ (q w = f b ∧ q v = f a)) := by
    rcases hTimes with h | h
    · rw [h.1,h.2]
      exact ⟨hCut,Or.inl ⟨hx.symm,hz'.symm⟩⟩
    · rw [h.1,h.2,hPeriod x]
      exact ⟨reverse_meridian_crosscut hCut, Or.inr ⟨hx.symm,hz'.symm⟩⟩
  have hTails' t :
      (∃ l ≤ t, q l ∉ closedRegion (f '' Icc a b ∪ P)) ∧ (∃ r ≥ t, q r ∉ closedRegion (f '' Icc a b ∪ P)) := by
    obtain ⟨⟨l,hl,hlK⟩,⟨r,hr,hrK⟩⟩ := hTails t
    have hSub : closedRegion (f '' Icc a b ∪ P) ⊆ K :=
      hAnnular.trans (sdiff_subset_sdiff_right interior_subset)
    exact ⟨⟨l,hl,fun h => hlK (hSub h)⟩,⟨r,hr,fun h => hrK (hSub h)⟩⟩
  obtain ⟨c,d,l,r,hac,hcd,hdb,hlr,hFeet,hClean,hJordan,hSub,hNoArc,hNoChord⟩ :=
    exists_clean_original_cap_of_transverse_annular_meridian f hf hPeriod hSimple q hq hInj hSegment hSwitch
      hab hShort' hw.2 hInit.2 hInit.1 hTails' (finite_periodic_meridian_contacts_on_bounded_interval f q hPeriod hFinite a b)
  exact ⟨c,d,l,r,hcd,(hdb.trans_lt hShort').trans_le (by linarith),hlr,hFeet,hClean,hJordan,
    hSub.trans hAnnular,hNoArc,hNoChord⟩

/-- A clean meridian cap cannot meet the physical meridian anywhere
except on its own chord. Any extra interior component would approach
one of the transverse feet through the same ray. -/
theorem clean_rendered_cap_meets_meridian_only_on_its_chord
    (f : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1))
    (q : ℝ → Plane) (hq : Continuous q) (hInj : Injective q)
    (hSwitch : MeridianSwitchesOriginalJordan q (range f))
    {a b u v : ℝ} (hab : a < b) (hShort : b < a+1) (huv : u < v)
    (hFoot : (q u = f a ∧ q v = f b) ∨ (q u = f b ∧ q v = f a)) :
    let A := f '' Icc a b
    let P := q '' Icc u v
    let J := A ∪ P
    IsCrosscut (range f) P (f a) (f b) → Disjoint (Ioo a b) (f ⁻¹' range q) →
    (∀ r : ℝ, (∃ x ≤ r, q x ∉ closedRegion J) ∧ (∃ y ≥ r, q y ∉ closedRegion J)) →
    q ⁻¹' closedRegion J ⊆ Icc u v := by
  let A := f '' Icc a b
  let P := q '' Icc u v
  let J := A ∪ P
  change IsCrosscut (range f) P (f a) (f b) → Disjoint (Ioo a b) (f ⁻¹' range q) → _
  intro hCut hNoArc hEscape
  have hPair := original_periodic_meridian_cutPair f hf hp hSimple hab hShort
  have hJ := hCut.isJordanCurve_union hPair
  have hClosed := isClosed_union_inside (jordan_curve_theorem hJ)
  have hInt := closedRegion_interior J hJ
  have hEnds : ({q u,q v} : Set Plane) = {f a,f b} := by
    rcases hFoot with h | h
    · rw [h.1,h.2]
    · rw [h.1,h.2,pair_comm]
  have hBoundary {t : ℝ} (ht : q t ∈ J) : t ∈ Icc u v := by
    rcases ht with ⟨x,hx,he⟩ | ⟨x,hx,he⟩
    · have hE : x ∈ f ⁻¹' range q := ⟨t,he.symm⟩
      have hNot : x ∉ Ioo a b := fun h => disjoint_left.mp hNoArc h hE
      have hFeet : q t ∈ ({f a,f b} : Set Plane) := by
        rcases lt_or_eq_of_le hx.1 with h | h
        · rcases lt_or_eq_of_le hx.2 with h' | h'
          · exact False.elim (hNot ⟨h,h'⟩)
          · exact Or.inr ((h' ▸ he).symm)
        · exact Or.inl ((h ▸ he).symm)
      rw [←hEnds] at hFeet
      rcases hFeet with h | h
      · rw [hInj h]
        exact ⟨le_rfl,huv.le⟩
      · rw [hInj h]
        exact ⟨huv.le,le_rfl⟩
    · exact hInj he ▸ hx
  have hFront {t : ℝ} (ht : q t ∈ frontier (closedRegion J)) : t ∈ Icc u v := by
    rcases hClosed.frontier_subset ht with h | h
    · exact hBoundary h
    · exact False.elim (ht.2 (hInt.symm ▸ h))
  have hInterior {t : ℝ} (ht : q t ∈ inside J) : False := by
    have hReal : q t ∈ interior (closedRegion J) := hInt.symm ▸ ht
    obtain ⟨l,r,hl,hr,hlF,_,hIn,_⟩ := WP.Topology.exists_meridian_interior_component
      (closedRegion J) hClosed q hq t hReal (hEscape t).1 (hEscape t).2
    have hlDom : l ∈ closure (q ⁻¹' interior (closedRegion J)) :=
      closure_mono hIn ((closure_Ioo (hl.trans hr).ne).symm ▸ ⟨le_rfl,(hl.trans hr).le⟩)
    have hAvoid := physical_meridian_avoids_cap_interior_near_its_chord q hInj hSwitch huv hFoot hCut hPair
      l (hFront hlF)
    have hNear : (q ⁻¹' interior (closedRegion J))ᶜ ∈ 𝓝 l := by
      rw [hInt]
      exact hAvoid
    obtain ⟨x,hx,hQ⟩ := mem_closure_iff_nhds.mp hlDom _ hNear
    exact hx hQ
  intro t ht
  rcases ht with h | h
  · exact hBoundary h
  · exact False.elim (hInterior h)

open Metric in
/-- Two distinct contacts of a genuine radial meridian of a compact
annulus yield an original clean cap in that same shell. The puncture and
the inner reference circle stay outside the closed cap. -/
theorem exists_clean_original_cap_of_two_radial_meridian_contacts
    (f q : ℝ → Plane) (hf : Continuous f) (hp : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) (hC : IsJordanCurve (range f))
    (hOrigin : (0 : Plane) ∈ inside (range f)) (R : ℝ)
    (hOutsideRef : ∀ t, Real.exp R < ‖f t‖)
    (hq : Continuous q) (hInj : Injective q) (hNorm : ∀ t, ‖q t‖ = Real.exp t)
    (hSegment : ∀ a b : ℝ, a ≤ b → q '' Icc a b = segment ℝ (q a) (q b))
    (hSwitch : MeridianSwitchesOriginalJordan q (range f))
    (hFinite : (Ico (0 : ℝ) 1 ∩ f ⁻¹' range q).Finite)
    (hTwo : ∃ a b : ℝ, a < b ∧ q a ∈ range f ∧ q b ∈ range f) :
    ∃ a b l r : ℝ, a < b ∧ b < a+1 ∧ l < r ∧
      ((q l = f a ∧ q r = f b) ∨ (q l = f b ∧ q r = f a)) ∧
      IsCrosscut (range f) (q '' Icc l r) (f a) (f b) ∧
      IsJordanCurve (f '' Icc a b ∪ (q '' Icc l r)) ∧
      closedRegion (f '' Icc a b ∪ (q '' Icc l r)) ⊆ closedRegion (range f) \ closedBall 0 (Real.exp R) ∧
      Disjoint (Ioo a b) (f ⁻¹' range q) ∧ Disjoint (q '' Ioo l r) (range f) := by
  classical
  let C := range f
  let D := closedBall (0 : Plane) (Real.exp R)
  let S := q ⁻¹' C
  have hFull : f '' Ico (0 : ℝ) 1 = C := by
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t,rfl⟩
    obtain ⟨x,hx,he⟩ := hp.exists_mem_Ico (show (0:ℝ) < 1 by norm_num) t 0
    exact ⟨x,by simpa only [zero_add] using hx,he.symm⟩
  have hRadii : S ⊆ q ⁻¹' (f '' (Ico (0 : ℝ) 1 ∩ f ⁻¹' range q)) := by
    intro t ht
    have htC : q t ∈ C := ht
    obtain ⟨u,hu,he⟩ := hFull.symm ▸ htC
    exact ⟨u,⟨hu,⟨t,he.symm⟩⟩,he⟩
  have hS : S.Finite := ((hFinite.image f).preimage hInj.injOn).subset hRadii
  obtain ⟨a,b,hab,ha,hb⟩ := hTwo
  have hFNonempty : hS.toFinset.Nonempty := ⟨b,hS.mem_toFinset.mpr hb⟩
  let v := hS.toFinset.max' hFNonempty
  have hv : q v ∈ C := hS.mem_toFinset.mp (Finset.max'_mem hS.toFinset hFNonempty)
  have hLargest (t : ℝ) (ht : q t ∈ C) : t ≤ v := Finset.le_max' _ _ (hS.mem_toFinset.mpr ht)
  have hav : a < v := hab.trans_le (hLargest b hb)
  have hDApart : Disjoint D C := by
    apply disjoint_left.mpr
    rintro _ hD ⟨t,rfl⟩
    exact (hOutsideRef t).not_ge (by simpa only [D,mem_closedBall,dist_zero_right] using hD)
  have hConn : IsPreconnected D := (convex_closedBall _ _).isPreconnected
  have hSep := jordan_curve_theorem hC
  have hNest : D ⊆ inside C := by
    have hCover : D ⊆ inside C ∪ outside C := by
      rw [inside_union_outside]
      exact disjoint_left.mp hDApart
    apply (hConn.subset_or_subset hSep.isOpen_inside hSep.isOpen_outside disjoint_inside_outside hCover).resolve_right
    intro hOut
    have hD0 : (0 : Plane) ∈ D := by simp [D,(Real.exp_pos R).le]
    exact disjoint_left.mp disjoint_inside_outside hOrigin (hOut hD0)
  have hRayOut : ∀ t ≥ a, q t ∉ D := by
    obtain ⟨x,hx⟩ := ha
    have hRa : Real.exp R < Real.exp a := by rw [← hNorm a,←hx]; exact hOutsideRef x
    intro t ht hD
    have hD' : Real.exp t ≤ Real.exp R := by simpa only [D,mem_closedBall,dist_zero_right,hNorm] using hD
    exact (hRa.trans_le (Real.exp_le_exp.mpr ht)).not_ge hD'
  have hAbove : ∀ t > v, q t ∉ C := fun t ht h => ht.not_ge (hLargest t h)
  have hOuterBound : Bornology.IsBounded (closedRegion C) := hC.isCompact.isBounded.union hSep.isBounded_inside
  obtain ⟨M,hM⟩ := hOuterBound.subset_closedBall (0 : Plane)
  have hTails (t : ℝ) : (∃ x ≤ t, q x ∉ closedRegion C \ interior D) ∧
      (∃ y ≥ t, q y ∉ closedRegion C \ interior D) := by
    let x := min t (R-1)
    let y := max t (Real.log (max M 1)+1)
    have hxR : x < R := (min_le_right t (R-1)).trans_lt (by linarith)
    have hxIn : q x ∈ interior D := by
      change q x ∈ interior (closedBall (0 : Plane) (Real.exp R))
      rw [interior_closedBall _ (Real.exp_pos _).ne',mem_ball,dist_zero_right,hNorm]
      exact Real.exp_lt_exp.mpr hxR
    have hPositive : 0 < max M 1 := zero_lt_one.trans_le (le_max_right M 1)
    have hyL : Real.log (max M 1) < y := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hyM : M < Real.exp y := by
      have h := Real.exp_lt_exp.mpr hyL
      rw [Real.exp_log hPositive] at h
      exact (le_max_left M 1).trans_lt h
    refine ⟨⟨x,min_le_left _ _,fun h => h.2 hxIn⟩,⟨y,le_max_left _ _,?_⟩⟩
    intro h
    have hY := hM h.1
    rw [mem_closedBall,dist_zero_right,hNorm] at hY
    exact hyM.not_ge hY
  exact exists_clean_original_cap_of_rendered_annular_return f hf hp hSimple hC D isClosed_closedBall
    hConn hNest q hq hInj hSegment hSwitch hav ha hv hRayOut hAbove hTails hFinite

end WP.Spectral.RelativeGeodesic
