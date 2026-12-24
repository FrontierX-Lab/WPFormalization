import Papers.WP.Proof.Tight.JointCuspSecant

/-! Outer arcs of a periodic, noninterlacing pairing of the actual
lifted intersection times. The chosen gap is strictly shorter than a period. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut.CuspInnermost
open Set Function

variable (H : Set ℝ) (e : ℝ → ℝ → Prop)

lemma nested (hcover : ∀ x ∈ H, ∃ y, e x y ∨ e y x)
    (hdis : ∀ x y u v, e x y → e u v → (x, y) ≠ (u, v) →
      {x, y} ∩ ({u, v} : Set ℝ) = ∅)
    (hplan : ∀ x y u v, e x y → e u v → x < u → u < y → y < v → False)
    (x y : ℝ) (h : e x y) (u : ℝ) (hu : u ∈ H) (hu' : u ∈ Ioo x y) :
    ∃ s t, e s t ∧ x < s ∧ t < y := by
  obtain ⟨v, h' | h'⟩ := hcover u hu
  · have hd : y ≠ v := by
      intro he
      have hm : y ∈ ({x, y} : Set ℝ) ∩ {u, v} := by simp [he]
      rw [hdis x y u v h h' (fun p => hu'.1.ne (congrArg Prod.fst p))] at hm
      exact hm
    exact ⟨u, v, h', hu'.1, (not_le.mp fun hh =>
      hplan x y u v h h' hu'.1 hu'.2 (lt_of_le_of_ne hh hd))⟩
  have hd : x ≠ v := by
    intro he
    have hm : x ∈ ({x, y} : Set ℝ) ∩ {v, u} := by simp [he]
    rw [hdis x y v u h h' (fun p => hu'.2.ne' (congrArg Prod.snd p))] at hm
    exact hm
  exact ⟨v, u, h', (not_le.mp fun hh =>
    hplan v u x y h' h (lt_of_le_of_ne hh hd.symm) hu'.1 hu'.2), hu'.2⟩

theorem choose (hfinite : ∀ x y, (H ∩ Icc x y).Finite)
    (hcover : ∀ x ∈ H, ∃ y, e x y ∨ e y x)
    (horder : ∀ x y, e x y → x < y)
    (hends : ∀ x y, e x y → x ∈ H ∧ y ∈ H)
    (hdis : ∀ x y u v, e x y → e u v → (x, y) ≠ (u, v) →
      {x, y} ∩ ({u, v} : Set ℝ) = ∅)
    (hplan : ∀ x y u v, e x y → e u v → x < u → u < y → y < v → False)
    (hne : H.Nonempty) (P : ℝ) (hP : 0 < P)
    (hshift : ∀ x y, e x y → e (x + P) (y + P)) :
    ∃ s t, e s t ∧ t < s + P ∧ ∀ w ∈ Ioo s t, w ∉ H := by
  classical
  obtain ⟨x, hx⟩ := hne
  obtain ⟨a, b, hab⟩ : ∃ a b, e a b := by
    obtain ⟨y, h | h⟩ := hcover x hx
    · exact ⟨x, y, h⟩
    exact ⟨y, x, h⟩
  let F := {q : ℝ × ℝ | e q.1 q.2 ∧ a ≤ q.1 ∧ q.2 ≤ b}
  have hF : F.Finite := by
    apply ((hfinite a b).prod (hfinite a b)).subset
    rintro ⟨u, v⟩ ⟨he, hu, hv⟩
    have h := horder u v he
    exact ⟨⟨(hends _ _ he).1, hu, h.le.trans hv⟩,
      (hends _ _ he).2, hu.trans h.le, hv⟩
  have hN : F.Nonempty := ⟨(a, b), hab, le_rfl, le_rfl⟩
  obtain ⟨⟨s, t⟩, ⟨h, hs, ht⟩, hmin⟩ :=
    Set.exists_min_image F (fun q => q.2 - q.1) hF hN
  refine ⟨s, t, h, ?_, ?_⟩
  · have hh := hshift s t h
    have hne' : (s, t) ≠ (s + P, t + P) := by
      intro he
      exact (lt_add_of_pos_right s hP).ne (congrArg Prod.fst he)
    rcases lt_trichotomy t (s + P) with hlt | he | hgt
    · exact hlt
    · have hm : t ∈ ({s, t} : Set ℝ) ∩ {s + P, t + P} := by simp [he]
      rw [hdis _ _ _ _ h hh hne'] at hm
      exact hm.elim
    exact (hplan _ _ _ _ h hh (lt_add_of_pos_right s hP) hgt (lt_add_of_pos_right t hP)).elim
  intro u hu hH
  obtain ⟨r, w, he, hr, hw⟩ := nested H e hcover hdis hplan s t h u hH hu
  have him : (r, w) ∈ F := ⟨he, hs.trans hr.le, hw.le.trans ht⟩
  have hlt : w - r < t - s := sub_lt_sub hw hr
  exact hlt.not_ge (hmin _ him)

end WP.V5.GenuineChildCut.CuspInnermost
end
