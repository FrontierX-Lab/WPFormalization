import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShieldSplit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallSequence

/-! Each protected side tree with positive width prohibits the given local
crossing inside the full cyclic graph. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open Visibility

def addHeight (x : ℤ) (v : Site) : Site := (v.1, v.2 + x)

theorem addHeight_inj (x : ℤ) : Function.Injective (addHeight x) := by
  rintro ⟨u, y⟩ ⟨v, z⟩ h
  simpa [addHeight] using h

theorem sites_add (t : Forest) (x y : ℤ) :
    sites t (x + y) = (sites t x).map (addHeight y) := by
  induction t generalizing x with
  | nil => rfl
  | node i l r hl hr =>
    rw [sites, sites, show offspring (x + y) i = offspring x i + y by unfold offspring; omega,
      hl, hr]
    simp only [List.map_cons, List.map_append, List.map_map]
    rfl

variable {V : Type} {c : CyclicLabelledContour V} {A E a b m : ℕ} {x p : ℤ}

theorem tracks_contour (hm : 0 < m) (q : PlaneLabelledTree m) :
    Tracks (originalPlaneLabelledTreeContour hm q).contour 0
      (sites (originalPlaneSpatialTree q) 0) := by
  intro i hi
  rw [Nat.zero_add]
  refine ⟨congrArg Prod.snd (corner_site hm q i hi), ?_⟩
  intro j hj he
  rw [Nat.zero_add] at he
  rw [← corner_site hm q i hi, ← corner_site hm q j hj, he]

theorem Tracks.wallSlot (hm : 0 < m) (q : PlaneLabelledTree m)
    (h : Tracks c A (sites (originalPlaneSpatialTree q) x)) (hb : A + 2 * m ≤ E)
    (hd : floorLabel (originalPlaneSpatialTree q) 0 + x < p) :
    WallSlot c (originalPlaneLabelledTreeContour hm q).contour A (2 * m) E x p := by
  have ht : sites (originalPlaneSpatialTree q) x =
      (sites (originalPlaneSpatialTree q) 0).map (addHeight x) := by
    simpa only [zero_add] using sites_add (originalPlaneSpatialTree q) 0 x
  rw [ht] at h
  let C := originalPlaneLabelledTreeContour hm q
  have h₀ (i : ℕ) (hi : i ≤ 2 * m) :
      i < (sites (originalPlaneSpatialTree q) 0).length := by rw [sites_length]; omega
  have h₁ (i : ℕ) (hi : i ≤ 2 * m) :
      i < ((sites (originalPlaneSpatialTree q) 0).map (addHeight x)).length := by
    rw [List.length_map]
    exact h₀ i hi
  refine ⟨hb, ?_, ?_, ?_⟩
  · intro j hj
    have he := (h j (h₁ _ hj)).1
    rw [List.getElem_map, ← corner_site hm q j (h₀ _ hj)] at he
    exact he
  · intro i hi j hj he
    have hh := (h i (h₁ _ hi)).2 j (h₁ _ hj) he
    rw [List.getElem_map, List.getElem_map] at hh
    have hv := addHeight_inj x hh
    rw [← corner_site hm q i (h₀ _ hi), ← corner_site hm q j (h₀ _ hj)] at hv
    exact Subtype.ext hv
  · obtain ⟨v, hv⟩ := C.contour.minimum_attained
    obtain ⟨k, rfl⟩ := C.visits v
    refine ⟨k.val, k.isLt.le.trans_eq (originalPlaneSpatialContour_duration q), ?_⟩
    change C.contour.label (C.contour.corner k.val) + x < p
    rw [C.contour_corner_fin, hv]
    exact lt_of_le_of_lt (add_le_add_left (minimum_le_floor hm q) _) hd

theorem Region.shield {K R : ℕ} {t : Forest}
    (h : Region c a b (band K R) A t x) (hb : b ≤ E)
    (hx : band K R < x) (hp : legal K R p) (hw : wall K R (x - p) t) :
    Shield c E a b A (A + 2 * t.numNodes) (p - 2 * R) p R ∧
      ∃ j, A ≤ j ∧ j ≤ A + 2 * t.numNodes ∧ c.label (c.corner j) < p - 2 * R := by
  obtain ⟨⟨n, q⟩, he⟩ := originalForest_surj t
  change originalPlaneSpatialTree q = t at he
  subst t
  obtain ⟨hm, _, _, hd, hf⟩ := hw
  rw [original_size] at hm ⊢
  have hh := h.2.1
  rw [original_size] at hh
  have ht := Tracks.wallSlot hm q h.2.2.1 (hh.trans hb)
    (show floorLabel (originalPlaneSpatialTree q) 0 + x < p - 2 * R by omega)
  have hg := h.endpoints hx
  have hv := Anchor.swap hp.2 h.2.2.2.1 h.2.2.2.2 hg.1 hg.2
  rw [original_size] at hv
  refine ⟨ht.shield (by omega) hv ?_, ?_⟩
  · intro D hD s u hc
    rw [show p - 2 * (R : ℤ) - x = -(x - p) - 2 * R by omega,
      show p - x = -(x - p) by omega] at hc
    exact hf n hm q rfl D hD s u hc
  · obtain ⟨j, hj, hlow⟩ := ht.2.2.2
    exact ⟨A + j, by omega, by omega, (ht.2.1 j hj).trans_lt hlow⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
