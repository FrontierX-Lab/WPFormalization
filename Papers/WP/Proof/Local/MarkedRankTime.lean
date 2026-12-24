import Papers.WP.Proof.Local.MarkedSpatialRankScale

/-! A mesh of genuine preorder indices. At time one select the last
vertex, and retain the full leaf count as a lower bound for the mesh. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry

theorem red_sum_le (s : MarkedSpatialShape) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0) :
    (s.code.map Prod.snd).sum ≤ s.code.length := by
  have h (m : ℕ × ℕ) (hm : m ∈ s.code) : m.2 ≤ 1 := by
    by_contra! h
    rw [originalOrdinaryMarkedWordLaw_atom _ s.complete] at hs
    exact hs (List.prod_eq_zero_iff.mpr (List.mem_map.mpr
      ⟨m,hm,ordinaryMarkedOffspringWeight_eq_zero_of_two_le m.1 m.2 h⟩))
  generalize s.code = w at h ⊢
  clear hs
  induction w with
  | nil => simp
  | cons m w ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons, Nat.add_comm w.length]
    exact Nat.add_le_add (h m List.mem_cons_self) (ih fun a ha => h _ (List.mem_cons_of_mem m ha))

theorem length_ge_leaves (N : ℕ) : ∀ᵐ t ∂ChildLaw.conditionedChild N,
    N ≤ (ordinaryMarkedWordReadout t).length := by
  have hsize : ∀ᵐ t ∂ChildLaw.conditionedChild N, t.1.numLeaves = N := by
    unfold ChildLaw.conditionedChild
    apply Measure.ae_smul_measure
    exact ae_restrict_mem (ChildLaw.measurableSet_childSize N)
  filter_upwards [ae_actual_shape N,hsize] with t ht hn
  obtain ⟨⟨u,rfl⟩,s,hs,hpos⟩ := ht
  have h := s.red_sum_le hpos
  rwa [hs,ordinaryMarkedWordReadout_red_sum,hn] at h

def index (w : Word) (x : I) := min ⌊w.length * (x:ℝ)⌋₊ (w.length - 1)

theorem index_lt {w : Word} (hw : 0 < w.length) (x : I) : index w x < w.length := by
  unfold index
  omega

theorem index_mono (w : Word) : Monotone (index w) := by
  intro x y h
  exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left (show (x:ℝ) ≤ y from h)
    (Nat.cast_nonneg _))) le_rfl

theorem rankTime_val (w : Word) (i : ℕ) (hi : i ≤ w.length) :
    (rankTime w i : ℝ) = (i:ℝ) / w.length := by
  change ((min i w.length : ℕ) : ℝ) / _ = _
  rw [min_eq_left hi]

theorem index_close {w : Word} (hw : 0 < w.length) (x : I) :
    dist (rankTime w (index w x)) x ≤ 1 / (w.length : ℝ) := by
  have hn : 0 < (w.length:ℝ) := Nat.cast_pos.mpr hw
  rw [Subtype.dist_eq,Real.dist_eq,rankTime_val w _ (index_lt hw x).le]
  have hi : (index w x : ℝ) ≤ w.length * (x:ℝ) :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (mul_nonneg hn.le x.property.1))
  have hu : w.length * (x:ℝ) ≤ (index w x : ℝ) + 1 := by
    unfold index
    rw [Nat.cast_min]
    have hf := Nat.lt_floor_add_one ((w.length:ℝ) * (x:ℝ))
    have hg := mul_le_of_le_one_right hn.le x.property.2
    rw [Nat.cast_sub hw,Nat.cast_one]
    rcases le_total (⌊(w.length:ℝ) * (x:ℝ)⌋₊ : ℝ) ((w.length:ℝ) - 1) with h|h
    · rw [min_eq_left h]; exact hf.le
    · rw [min_eq_right h]; linarith
  rw [div_sub' hn.ne',abs_div,abs_of_pos hn]
  exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) hn.le

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
