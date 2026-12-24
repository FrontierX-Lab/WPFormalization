import Papers.WP.Proof.Topology.Crosscut.UnitDiskCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicAnnularMeridianCap
import Mathlib.Algebra.Field.Periodic
import Vendor.PlanarJordan.Schoenflies.Concatenate

/-! The two arcs used by a physical meridian cap have the literal
original periodic parameters on the original rendered curve. -/

noncomputable section
set_option autoImplicit false

open Filter Function Set Topology Schoenflies WP.Topology.PlanarCrosscutClosedCells

namespace WP.Spectral.RelativeGeodesic

private theorem integer_shift_of_periodic_curve_eq (f : ℝ → Plane) (hPeriod : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) {x y : ℝ} (h : f x = f y) :
    ∃ n : ℤ, y = x + (n : ℝ) := by
  have hFrac (t : ℝ) : f (Int.fract t) = f t := by
    simpa only [Int.fract, mul_one] using hPeriod.sub_int_mul_eq (⌊t⌋) (x := t)
  have he : Int.fract x = Int.fract y := hSimple
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    ((hFrac x).trans (h.trans (hFrac y).symm))
  refine ⟨⌊y⌋ - ⌊x⌋, ?_⟩
  rw [Int.cast_sub]
  dsimp only [Int.fract] at he
  linarith only [he]

/-- A simple unit-periodic curve is injective on every strictly shorter closed interval. -/
theorem original_periodic_curve_injOn_short (f : ℝ → Plane) (hPeriod : Periodic f 1)
    (hSimple : InjOn f (Ico (0 : ℝ) 1)) {a b : ℝ} (hShort : b < a + 1) :
    InjOn f (Icc a b) := by
  intro x hx y hy he
  obtain ⟨n, hn⟩ := integer_shift_of_periodic_curve_eq f hPeriod hSimple he
  have hLow : (-1 : ℝ) < (n : ℝ) := by linarith [hx.2, hy.1]
  have hHigh : (n : ℝ) < 1 := by linarith [hx.1, hy.2]
  have hl : (-1 : ℤ) < n := by exact_mod_cast hLow
  have hh : n < (1 : ℤ) := by exact_mod_cast hHigh
  have h0 : n = 0 := by omega
  simpa only [h0, Int.cast_zero, add_zero] using hn.symm

private theorem range_periodic_curve_full_period (f : ℝ → Plane) (hPeriod : Periodic f 1) (a : ℝ) :
    f '' Icc a (a + 1) = range f := by
  refine Subset.antisymm (image_subset_range _ _) ?_
  rintro _ ⟨t, rfl⟩
  let s := a + Int.fract (t - a)
  have hs : s ∈ Icc a (a + 1) := by
    constructor
    · exact le_add_of_nonneg_right (Int.fract_nonneg _)
    · dsimp only [s]
      exact add_le_add (le_refl a) (Int.fract_lt_one (t - a)).le
  have hEq : s = t - ((⌊t - a⌋ : ℤ) : ℝ) * 1 := by
    dsimp only [s, Int.fract]
    ring
  exact ⟨s, hs, hEq.symm ▸ hPeriod.sub_int_mul_eq (⌊t - a⌋) (x := t)⟩

private theorem periodic_image_isArcBetween (f : ℝ → Plane) (hf : Continuous f)
    {a b : ℝ} (hab : a < b) (hInj : InjOn f (Icc a b)) :
    IsArcBetween (f '' Icc a b) (f a) (f b) := by
  let e (t : ℝ) := Schoenflies.reparam a b t
  let C : C(unitInterval, Plane) := ⟨fun t => f (e t.val),
    hf.comp (continuous_reparam.comp continuous_subtype_val)⟩
  have hRange : e '' Set.Icc (0 : ℝ) 1 = Icc a b := by
    dsimp only [e]
    rw [image_reparam_I, uIcc_of_le hab.le]
  have hIn (t : unitInterval) : e t.val ∈ Icc a b := hRange ▸ mem_image_of_mem e t.property
  have hC : Injective C := fun u v h => Subtype.ext
    (reparam_injective hab.ne (hInj (hIn u) (hIn v) h))
  have hImage : range C = f '' Icc a b := by
    rw [← hRange, image_image]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.val, t.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  have h := WP.Topology.DiskCrosscut.range_isArcBetween C hC
  rw [hImage] at h
  simpa [C, e, Schoenflies.reparam, add_sub_cancel] using h

/-- Cutting the original real-periodic parametrization at two marked
points uses exactly its two genuine chronological intervals. -/
theorem original_periodic_meridian_cutPair (f : ℝ → Plane) (hf : Continuous f)
    (hPeriod : Periodic f 1) (hSimple : InjOn f (Ico (0 : ℝ) 1))
    {a b : ℝ} (hab : a < b) (hShort : b < a + 1) :
    IsCutPair (range f) (f a) (f b) (f '' Icc a b) (f '' Icc b (a + 1)) := by
  have hFirst := periodic_image_isArcBetween f hf hab (original_periodic_curve_injOn_short f hPeriod hSimple hShort)
  have hBound : a + 1 < b + 1 := by linarith
  have hSecond := periodic_image_isArcBetween f hf hShort (original_periodic_curve_injOn_short f hPeriod hSimple hBound)
  rw [hPeriod a] at hSecond
  refine ⟨hFirst, hSecond.reverse, ?_, ?_⟩
  · rw [← image_union, Icc_union_Icc_eq_Icc hab.le hShort.le, range_periodic_curve_full_period f hPeriod]
  · apply Subset.antisymm
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, he⟩
      obtain ⟨n, hn⟩ := integer_shift_of_periodic_curve_eq f hPeriod hSimple he.symm
      have hn₀ : (0 : ℝ) ≤ (n : ℝ) := by linarith [hx.2, hy.1]
      have hn₁ : (n : ℝ) ≤ 1 := by linarith [hx.1, hy.2]
      have h₀ : (0 : ℤ) ≤ n := by exact_mod_cast hn₀
      have h₁ : n ≤ (1 : ℤ) := by exact_mod_cast hn₁
      have hCases : n = 0 ∨ n = 1 := by omega
      rcases hCases with h | h
      · have heq : x = b := by rw [h, Int.cast_zero, add_zero] at hn; linarith [hx.2, hy.1]
        exact Or.inr (congrArg f heq)
      · have heq : x = a := by rw [h, Int.cast_one] at hn; linarith [hx.1, hy.2]
        exact Or.inl (congrArg f heq)
    · rintro _ (rfl | rfl)
      · exact ⟨⟨a, ⟨le_rfl, hab.le⟩, rfl⟩, ⟨a + 1, ⟨hShort.le, le_rfl⟩, hPeriod a⟩⟩
      · exact ⟨⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, ⟨b, ⟨le_rfl, hShort.le⟩, rfl⟩⟩

/-- The clean planar cap selects an actual original-time interval of
the unchanged rendered contour, including its correct lifted seam. -/
theorem exists_annular_cap_with_original_periodic_times (f : ℝ → Plane) (hf : Continuous f)
    (hPeriod : Periodic f 1) (hSimple : InjOn f (Ico (0 : ℝ) 1))
    {a b : ℝ} (hab : a < b) (hShort : b < a + 1) (P inner : Set Plane)
    (hCut : IsCrosscut (range f) P (f a) (f b))
    (hInner : IsPreconnected inner) (hInside : inner ⊆ inside (range f) \ P) :
    ∃ c d : ℝ, c < d ∧ d < c + 1 ∧
      ((c = a ∧ d = b) ∨ (c = b ∧ d = a + 1)) ∧
      IsJordanCurve (f '' Icc c d ∪ P) ∧
      closedRegion (f '' Icc c d ∪ P) ⊆ closedRegion (range f) \ inner := by
  let pair := original_periodic_meridian_cutPair f hf hPeriod hSimple hab hShort
  obtain ⟨A, hA, hJordan, hSub⟩ := exists_annular_crosscut_cap hCut pair hInner hInside
  rcases hA with h | h
  · exact ⟨a, b, hab, hShort, Or.inl ⟨rfl, rfl⟩, h ▸ hJordan, h ▸ hSub⟩
  · refine ⟨b, a + 1, hShort, ?_, Or.inr ⟨rfl, rfl⟩, h ▸ hJordan, h ▸ hSub⟩
    linarith only [hab]

/-- The inner arc of a fresh crosscut is the original chronological
subinterval. The resulting closed cap stays in the original cap. -/
theorem original_periodic_subcap_of_nested_meridian (f : ℝ → Plane) (hf : Continuous f)
    {a c d b : ℝ} (hac : a < c) (hcd : c < d) (hdb : d < b)
    (hInj : InjOn f (Icc a b)) (P Q : Set Plane)
    (hP : IsArcBetween P (f a) (f b))
    (hMeet : f '' Icc a b ∩ P = {f a, f b})
    (hCut : IsCrosscut (f '' Icc a b ∪ P) Q (f c) (f d)) :
    IsJordanCurve (f '' Icc c d ∪ Q) ∧
      closedRegion (f '' Icc c d ∪ Q) ⊆ closedRegion (f '' Icc a b ∪ P) := by
  let L := f '' Icc a c
  let M := f '' Icc c d
  let R := f '' Icc d b
  have hL : Icc a c ⊆ Icc a b := Icc_subset_Icc le_rfl ((hcd.trans hdb).le)
  have hM : Icc c d ⊆ Icc a b := Icc_subset_Icc hac.le hdb.le
  have hR : Icc d b ⊆ Icc a b := Icc_subset_Icc (hac.trans hcd).le le_rfl
  have meetP (x : ℝ) (hx : x ∈ Icc a b) (hp : f x ∈ P) : x = a ∨ x = b := by
    have he : f x ∈ ({f a, f b} : Set Plane) := hMeet ▸ ⟨mem_image_of_mem f hx, hp⟩
    rcases he with h | h
    · exact Or.inl (hInj hx ⟨le_rfl, (hac.trans (hcd.trans hdb)).le⟩ h)
    · exact Or.inr (hInj hx ⟨(hac.trans (hcd.trans hdb)).le, le_rfl⟩ h)
  have hLeft := periodic_image_isArcBetween f hf hac (hInj.mono hL)
  have hMiddle := periodic_image_isArcBetween f hf hcd (hInj.mono hM)
  have hRight := periodic_image_isArcBetween f hf hdb (hInj.mono hR)
  have hLP : IsArcBetween (L ∪ P) (f c) (f b) := by
    apply hLeft.reverse.concatenate hP
    rintro _ ⟨t,ht,rfl⟩ hp
    rcases meetP t (hL ht) hp with h | h
    · exact congrArg f h
    · exact False.elim ((hcd.trans hdb).not_ge (h ▸ ht.2))
  have hOther : IsArcBetween ((L ∪ P) ∪ R) (f c) (f d) := by
    apply hLP.concatenate hRight.reverse
    rintro _ (⟨s,hs,rfl⟩ | hp) ⟨t,ht,he⟩
    · exact False.elim (hcd.not_ge (ht.1.trans ((hInj (hR ht) (hL hs) he).symm ▸ hs.2)))
    · have hp' : f t ∈ P := he.symm ▸ hp
      rcases meetP t (hR ht) hp' with h | h
      · exact False.elim ((hac.trans hcd).not_ge (h ▸ ht.1))
      · exact he.symm.trans (congrArg f h)
  have hPair : IsCutPair (f '' Icc a b ∪ P) (f c) (f d) M ((L ∪ P) ∪ R) := by
    refine ⟨hMiddle, hOther, ?_, ?_⟩
    · have hUnion : (L ∪ M) ∪ R = f '' Icc a b := by
        dsimp only [L, M, R]
        rw [← image_union, Icc_union_Icc_eq_Icc hac.le hcd.le,
          ← image_union, Icc_union_Icc_eq_Icc (hac.trans hcd).le hdb.le]
      rw [← hUnion]
      ext x
      simp only [mem_union]
      tauto
    · apply Subset.antisymm
      · rintro _ ⟨⟨t,ht,rfl⟩,(⟨s,hs,he⟩ | hp) | ⟨s,hs,he⟩⟩
        · have hst := hInj (hL hs) (hM ht) he
          have ht' : t ≤ c := hst ▸ hs.2
          exact Or.inl (congrArg f (le_antisymm ht' ht.1))
        · rcases meetP t (hM ht) hp with h | h
          · exact False.elim (hac.not_ge (h ▸ ht.1))
          · exact False.elim (hdb.not_ge (h ▸ ht.2))
        · have hst := hInj (hR hs) (hM ht) he
          have ht' : d ≤ t := hst ▸ hs.1
          exact Or.inr (congrArg f (le_antisymm ht.2 ht'))
      · rintro _ (rfl | rfl)
        · exact ⟨mem_image_of_mem f ⟨le_rfl,hcd.le⟩,
            Or.inl (Or.inl (mem_image_of_mem f ⟨hac.le,le_rfl⟩))⟩
        · exact ⟨mem_image_of_mem f ⟨hcd.le,le_rfl⟩,
            Or.inr (mem_image_of_mem f ⟨le_rfl,hdb.le⟩)⟩
  exact ⟨hCut.isJordanCurve_union hPair, (closed_partition hCut hPair).symm ▸ subset_union_left⟩

/-- Away from its two feet, the outer arc of a meridian cap has the
same local inside as the original outer Jordan disk. -/
theorem meridian_cap_inside_agrees_near_outer_arc {C P A B : Set Plane} {p q x : Plane}
    (hCut : IsCrosscut C P p q) (hPair : IsCutPair C p q A B) (hx : x ∈ A \ {p, q}) :
    ∀ᶠ y in 𝓝 x, y ∈ inside (A ∪ P) ↔ y ∈ inside C := by
  have hxOther : x ∉ closedRegion (B ∪ P) := by
    rintro ((hxB | hxP) | hxB)
    · exact hx.2 (hPair.inter_eq ▸ ⟨hx.1, hxB⟩)
    · exact inside_subset_compl (hCut.sdiff_subset ⟨hxP, hx.2⟩) (hPair.fst_subset hx.1)
    · exact inside_subset_compl ((hCut.side_subset (fun _ h => jordan_curve_theorem h)
        hPair.symm hxB).1) (hPair.fst_subset hx.1)
  have hOtherClosed := isClosed_union_inside (jordan_curve_theorem (hCut.isJordanCurve_union hPair.symm))
  filter_upwards [hOtherClosed.isOpen_compl.mem_nhds hxOther] with y hy
  rw [side_eq_diff_closed_other hCut hPair.symm]
  exact ⟨fun h => h.1, fun h => ⟨h, hy⟩⟩

/-- The genuine meridian interval entering a compact carrier at a
transverse contact has that contact as one of its two endpoints. -/
theorem exists_meridian_interior_component_incident_to_contact
    {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsClosed K)
    (q : ℝ → X) (hq : Continuous q) {t : ℝ} (ht : q t ∈ frontier K)
    (hEscape : ∀ r : ℝ, (∃ x ≤ r, q x ∉ K) ∧ (∃ y ≥ r, q y ∉ K))
    (hEntry : ∃ ε > 0, MapsTo q (Ioo (t - ε) t) (interior K) ∨
      MapsTo q (Ioo t (t + ε)) (interior K)) :
    ∃ a b : ℝ, a < b ∧ (a = t ∨ b = t) ∧ q a ∈ frontier K ∧ q b ∈ frontier K ∧
      MapsTo q (Ioo a b) (interior K) ∧ MapsTo q (Icc a b) K := by
  obtain ⟨ε, hε, hLeft | hRight⟩ := hEntry
  · let r := t - ε / 2
    have hr : r ∈ Ioo (t - ε) t := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    obtain ⟨a,b,ha,hb,haF,hbF,hI,hC⟩ := WP.Topology.exists_meridian_interior_component K hK q hq
      r (hLeft hr) (hEscape r).1 (hEscape r).2
    have he : b = t := by
      rcases lt_trichotomy b t with h | h | h
      · exact False.elim (hbF.2 (hLeft ⟨hr.1.trans hb,h⟩))
      · exact h
      · exact False.elim (ht.2 (hI ⟨ha.trans hr.2,h⟩))
    exact ⟨a,b,ha.trans hb,Or.inr he,haF,hbF,hI,hC⟩
  · let r := t + ε / 2
    have hr : r ∈ Ioo t (t + ε) := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
    obtain ⟨a,b,ha,hb,haF,hbF,hI,hC⟩ := WP.Topology.exists_meridian_interior_component K hK q hq
      r (hRight hr) (hEscape r).1 (hEscape r).2
    have he : a = t := by
      rcases lt_trichotomy a t with h | h | h
      · exact False.elim (ht.2 (hI ⟨h,hr.1.trans hb⟩))
      · exact h
      · exact False.elim (haF.2 (hRight ⟨h,ha.trans hr.2⟩))
    exact ⟨a,b,ha.trans hb,Or.inl he,haF,hbF,hI,hC⟩

end WP.Spectral.RelativeGeodesic
