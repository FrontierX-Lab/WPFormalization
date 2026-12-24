import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourPeriodClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeWindows

/-! Complete original red visits in a physical unit-interval window. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped unitInterval

namespace WP.V5.Brownian.BC
open Common CyclicReroot WP.V5.Brownian.BC.Geometry

/-- The full visits between two clock times are exactly the consecutive
indices between the natural ceiling of the start and the floor of the end. -/
theorem complete_contour_visit_iff (D : ℕ) (hD : 0 < D) (s u : I) (i : ℕ) :
    ((s:ℝ) ≤ i/(D:ℝ) ∧ ((i:ℝ)+1)/(D:ℝ) ≤ u) ↔
      ⌈(D:ℝ)*(s:ℝ)⌉₊ ≤ i ∧ i+1 ≤ ⌊(D:ℝ)*(u:ℝ)⌋₊ := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hu : 0 ≤ (D:ℝ)*(u:ℝ) := mul_nonneg hd.le u.2.1
  rw [Nat.ceil_le,Nat.le_floor_iff hu,le_div_iff₀ hd,div_le_iff₀ hd,Nat.cast_add,Nat.cast_one,
    mul_comm (s:ℝ),mul_comm (u:ℝ)]

/-- The open physical abscissae of a complete visit belong to the
requested contour window under the actual piecewise-affine clock. -/
theorem complete_contour_visit_abscissas_subset (D : ℕ) (hD : 0 < D)
    (x : ℕ → ℝ) (hx : StrictMono x) (s u : I) (i : ℕ)
    (hL : ⌈(D:ℝ)*(s:ℝ)⌉₊ ≤ i) (hR : i+1 ≤ ⌊(D:ℝ)*(u:ℝ)⌋₊) :
    Ioo (x i) (x (i+1)) ⊆
      Icc (interpolateContourAbscissas x ((D:ℝ)*(s:ℝ)))
        (interpolateContourAbscissas x ((D:ℝ)*(u:ℝ))) := by
  have hd : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hs : 0 ≤ (D:ℝ)*(s:ℝ) := mul_nonneg hd.le s.2.1
  have hu : 0 ≤ (D:ℝ)*(u:ℝ) := mul_nonneg hd.le u.2.1
  have hi₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hi₁ : (0:ℝ) ≤ (i+1:ℕ) := Nat.cast_nonneg _
  have hLeft := (strictMonoOn_interpolateContourAbscissas x hx).monotoneOn
    (show (D:ℝ)*(s:ℝ) ∈ Ici 0 from hs) (show (i:ℝ) ∈ Ici 0 from hi₀) (Nat.ceil_le.mp hL)
  have hRight := (strictMonoOn_interpolateContourAbscissas x hx).monotoneOn
    (show ((i+1:ℕ):ℝ) ∈ Ici 0 from hi₁) (show (D:ℝ)*(u:ℝ) ∈ Ici 0 from hu)
    ((Nat.le_floor_iff hu).mp hR)
  rw [interpolateContourAbscissas_at_integer] at hLeft hRight
  exact fun _ hy => ⟨hLeft.trans hy.1.le,hy.2.le.trans hRight⟩

/-- In the actual radius-two window count, both directed traversals of
every required edge lie in the same explicit consecutive index block. -/
theorem finiteContourOpposite_radius_two_full_indices (t : FiniteTree) (s u : I) :
    let D := (finiteContourOppositeVisits t).length
    ∃ G : Finset (Vertex (.inl t)),
      2*(t.1.numLeaves:ℝ)*((u:ℝ)-(s:ℝ)) ≤
        (G.card:ℝ)+16*(contourStackHeight (decode t.1 t.2):ℝ)+2 ∧
      (∀ v ∈ G, ∃ p, v.val = some p) ∧
      ∀ v ∈ G, ∀ e : Edge (.inl t), finiteContourEdgeWithinTwo t v e →
        ∀ i : Fin D, ((finiteContourOppositeVisits t).get i).1 = e.val →
          ⌈(D:ℝ)*(s:ℝ)⌉₊ ≤ i.val ∧ i.val+1 ≤ ⌊(D:ℝ)*(u:ℝ)⌋₊ := by
  intro D
  have hD : 0 < D := by
    dsimp only [D]
    rw [finiteContourOppositeVisits_length,finiteContourEdgeVisits_length]
    have h := t.1.numLeaves_pos
    omega
  obtain ⟨G,hCard,hEvery,hWin⟩ := finiteContour_radius_two_complete_vertices_addressed t
    (unitInterval.symm u) (unitInterval.symm s)
  change 2*(t.1.numLeaves:ℝ)*((1-(s:ℝ))-(1-(u:ℝ))) ≤ _ at hCard
  refine ⟨G,?_,hEvery,fun v hv e he i hi =>
    (complete_contour_visit_iff D hD s u i.val).mp
      ((finiteContourOppositeEdgeFullyVisited_iff t e s u).2 (hWin v hv e he) i hi)⟩
  simpa only [sub_sub_sub_cancel_left] using hCard

end WP.V5.Brownian.BC
