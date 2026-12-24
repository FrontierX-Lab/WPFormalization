import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingPhysicalIntegral

/-! The scaled McShane cut for one merged boundary or two new cuffs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def cuff (g j : ℕ) (r x : ℝ) (L : List ℝ) :=
  L[j]! / 2 *
    (flow g r (x + L[j]!) (L.eraseIdx j) + flow g r (x - L[j]!) (L.eraseIdx j))

def loop (g : ℕ) (r x : ℝ) (L : List ℝ) :=
  interior r x (fun t s => sheet (g - 1) r (t :: s :: L))

def parts (g k : ℕ) (p : ℕ → Bool) (r x : ℝ) (L : List ℝ) :=
  interior r x (fun t s => sheet k r (t :: choose p L) *
    sheet (g - k) r (s :: choose (fun i => !p i) L))

def pieces (g : ℕ) (r x : ℝ) (L : List ℝ) :=
  (∑ j ∈ Finset.range L.length, cuff g j r x L) + 1 / 2 * loop g r x L +
    1 / 2 * ∑ k ∈ Finset.range (g + 1), ∑ I ∈ (Finset.range L.length).powerset,
      parts g k (fun i => decide (i ∈ I)) r x L

theorem choose_nonnegative (p : ℕ → Bool) (L : List ℝ) (hp : ∀ x ∈ L, 0 ≤ x) :
    ∀ x ∈ choose p L, 0 ≤ x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  simp only [h, getElem!_pos]
  exact hp _ (List.getElem_mem _)

theorem loop_limit (h : PhysicalApproximation) (g : ℕ) (x : ℝ) (L : List ℝ)
    (hx : 0 < x) (hp : ∀ t ∈ L, 0 ≤ t) :
    Tendsto (fun r => loop g r x L) atTop (𝓝 (handle g x L)) := by
  apply interior_limit x hx.le (fun r t s => sheet (g - 1) r (t :: s :: L))
    _ (control_two h _ L hp)
  intro t s ht hs
  exact sheet_limit h _ (t :: s :: L) (by simpa [ht.le, hs.le] using hp)

theorem parts_limit (h : PhysicalApproximation) (g k : ℕ) (p : ℕ → Bool)
    (x : ℝ) (L : List ℝ) (hx : 0 < x) (hp : ∀ t ∈ L, 0 ≤ t) :
    Tendsto (fun r => parts g k p r x L) atTop (𝓝 (splitOff g k p x L)) := by
  have h₁ := choose_nonnegative p L hp
  have h₂ := choose_nonnegative (fun i => !p i) L hp
  refine interior_limit x hx.le
    (fun r t s => sheet k r (t :: choose p L) *
      sheet (g - k) r (s :: choose (fun i => !p i) L))
    (fun t s => W k (t :: choose p L) * W (g - k) (s :: choose (fun i => !p i) L))
    ((control_one h k _ h₁).product (control_one h (g - k) _ h₂)) ?_
  intro t s ht hs
  exact (sheet_limit h _ (t :: choose p L) (by simpa [ht.le] using h₁)).mul
    (sheet_limit h _ (s :: choose (fun i => !p i) L) (by simpa [hs.le] using h₂))

theorem pieces_limit (h : PhysicalApproximation) (g : ℕ) (x : ℝ) (L : List ℝ)
    (hx : 0 < x) (hp : ∀ t ∈ L, 0 ≤ t) :
    Tendsto (fun r => pieces g r x L) atTop (𝓝 (pants g L.length x L)) := by
  unfold pieces pants joined separated
  refine ((tendsto_finsetSum _ ?_).add ((loop_limit h g x L hx hp).const_mul _)).add
    ((tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun I _ =>
      parts_limit h g k (fun i => decide (i ∈ I)) x L hx hp).const_mul _)
  intro j _
  have he : ∀ t ∈ L.eraseIdx j, 0 ≤ t :=
    fun t ht => hp t (List.mem_of_mem_eraseIdx ht)
  exact ((flow_limit h g (x + L[j]!) _ he).add
    (flow_limit h g (x - L[j]!) _ he)).const_mul _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
