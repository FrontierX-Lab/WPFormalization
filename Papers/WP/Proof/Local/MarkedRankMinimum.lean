import Papers.WP.Proof.Local.MarkedRankTime

/-! Discrete and continuous interval minima on the arity path. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot

def intervalMin (x y : I) (f : C(I, ℝ)) : ℝ := sInf (f '' uIcc x y)

def sampledMin (w : Word) (x y : I) (f : C(I, ℝ)) : ℝ :=
  (Finset.Icc (min (index w x) (index w y)) (max (index w x) (index w y))).inf'
    (Finset.nonempty_Icc.mpr min_le_max) (fun i => f (rankTime w i))

theorem min_point (x y : I) (f : C(I, ℝ)) :
    ∃ u ∈ uIcc x y, intervalMin x y f = f u ∧ ∀ v ∈ uIcc x y, f u ≤ f v := by
  obtain ⟨u, hu, h⟩ := isCompact_uIcc.exists_isMinOn
    (⟨x, left_mem_uIcc⟩ : (uIcc x y).Nonempty) f.continuous.continuousOn
  refine ⟨u,hu,?_,fun v hv => h hv⟩
  exact (IsLeast.csInf_eq ⟨mem_image_of_mem f hu, by
    rintro _ ⟨v,hv,rfl⟩; exact h hv⟩)

theorem rankTime_le {w : Word} (i k : ℕ) (h : i ≤ k) (hk : k ≤ w.length) :
    rankTime w i ≤ rankTime w k := by
  change (rankTime w i : ℝ) ≤ rankTime w k
  rw [rankTime_val w i (h.trans hk),rankTime_val w k hk]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem sample_covered {w : Word} (hw : 0 < w.length) {x y : I} (h : x ≤ y)
    (i : ℕ) (hi : i ∈ Finset.Icc (index w x) (index w y)) :
    ∃ u ∈ Icc x y, dist (rankTime w i) u ≤ 1 / (w.length : ℝ) := by
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
  rcases le_total (rankTime w i) x with hix|hxi
  · refine ⟨x,left_mem_Icc.mpr h,?_⟩
    have hh := index_close hw x
    have hl := rankTime_le _ _ h1 (h2.trans (index_lt hw y).le)
    rw [Subtype.dist_eq,Real.dist_eq,abs_le] at hh ⊢
    change (rankTime w (index w x) : ℝ) ≤ rankTime w i at hl
    change (rankTime w i : ℝ) ≤ x at hix
    exact ⟨by linarith [hh.1],le_trans (sub_nonpos.mpr hix) (by positivity)⟩
  rcases le_total (rankTime w i) y with hiy|hyi
  · exact ⟨_,⟨hxi,hiy⟩,by rw [dist_self]; positivity⟩
  · refine ⟨y,right_mem_Icc.mpr h,?_⟩
    have hh := index_close hw y
    have hu := rankTime_le _ _ h2 (index_lt hw y).le
    rw [Subtype.dist_eq,Real.dist_eq,abs_le] at hh ⊢
    change (rankTime w i : ℝ) ≤ rankTime w (index w y) at hu
    change (y : ℝ) ≤ rankTime w i at hyi
    exact ⟨le_trans (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr hyi), by linarith [hh.2]⟩

theorem min_approx_ordered {w : Word} (hw : 0 < w.length) {x y : I} (h : x ≤ y)
    (f : C(I, ℝ)) (a : ℝ) (hm : ∀ u v : I, dist u v ≤ 1 / (w.length : ℝ) → dist (f u) (f v) ≤ a) :
    |sampledMin w x y f - intervalMin x y f| ≤ a := by
  obtain ⟨u,hu,he,hmin⟩ := min_point x y f
  rw [uIcc_of_le h] at hu hmin
  have hi := index_mono w h
  rw [he]
  simp only [sampledMin,min_eq_left hi,max_eq_right hi]
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le]
    apply Finset.le_inf'
    intro i hI
    obtain ⟨v,hv,hc⟩ := sample_covered hw h i hI
    have hh := hm _ _ hc
    rw [Real.dist_eq,abs_le] at hh
    linarith [hmin v hv]
  · rw [sub_le_iff_le_add]
    refine (Finset.inf'_le (fun i => f (rankTime w i))
      (Finset.mem_Icc.mpr ⟨index_mono w hu.1,index_mono w hu.2⟩)).trans ?_
    have hh := hm _ _ (index_close hw u)
    rw [Real.dist_eq,abs_le] at hh
    linarith

theorem min_approx {w : Word} (hw : 0 < w.length) (x y : I)
    (f : C(I, ℝ)) (a : ℝ) (hm : ∀ u v : I, dist u v ≤ 1 / (w.length : ℝ) → dist (f u) (f v) ≤ a) :
    |sampledMin w x y f - intervalMin x y f| ≤ a := by
  rcases le_total x y with h|h
  · exact min_approx_ordered hw h _ _ hm
  · simpa only [sampledMin,intervalMin,uIcc_comm y x,min_comm (index w y) (index w x),
      max_comm (index w y) (index w x)] using min_approx_ordered hw h _ _ hm

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
