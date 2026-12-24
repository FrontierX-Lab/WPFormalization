import Papers.WP.Proof.Geometry.ActualCuspCutoff.FinitePacking

/-! The actual area packing at a vertex and at a triangle in N.3.
Uniform ball area bounds imply the three finite incidence bounds
used by the original graph and affine cutoff estimates. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Metric
open scoped ENNReal BigOperators Classical
universe u v w

namespace WP.V5.Spectral.PlanarCutoffs

private theorem selected_disjoint_cells_card_le {X : Type u} [MeasurableSpace X]
    {I : Type v} (s : Finset I) (μ : Measure X) (U : I → Set X) (S : Set X)
    {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hMeas : ∀ i, MeasurableSet (U i))
    (hDis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hSub : ∀ i ∈ s, U i ⊆ S) (hLow : ∀ i, ENNReal.ofReal a ≤ μ (U i))
    (hHigh : μ S ≤ ENNReal.ofReal C) :
    s.card ≤ ⌈C/a⌉₊ := by
  have hh := finite_disjoint_cell_count (I:=↥s) μ (fun i => U i.val) S a
    (fun i => hMeas i.val)
    (fun i j hij => hDis (fun h => hij (Subtype.ext h)))
    (fun i => hSub i.val i.property) (fun i => hLow i.val)
  rw [Fintype.card_coe] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hh.trans hHigh)
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal ha.le,
    ENNReal.toReal_ofReal hC] at h
  have hR : (s.card:ℝ) ≤ ((⌈C/a⌉₊ : ℕ):ℝ) :=
    ((le_div_iff₀ ha).mpr h).trans (Nat.le_ceil _)
  exact_mod_cast hR

/-- A vertex has at most two possible distinct neighbors per incident
triangle. This uses the actual one-skeleton edges, including repetitions
of an edge in adjacent faces. -/
theorem degree_le_twice_incident_triangle_count {V : Type v} [Fintype V]
    {I : Type w} [Fintype I] (G : SimpleGraph V) (verts : I → Finset V)
    (hThree : ∀ i, (verts i).card ≤ 3)
    (hEdge : ∀ v w, G.Adj v w → ∃ i, v ∈ verts i ∧ w ∈ verts i)
    (v : V) :
    G.degree v ≤ 2 * ((Finset.univ : Finset I).filter (fun i => v ∈ verts i)).card := by
  classical
  let T := (Finset.univ : Finset I).filter (fun i => v ∈ verts i)
  let N := fun i => (verts i).erase v
  have hSub : G.neighborFinset v ⊆ T.biUnion N := by
    intro w hw
    have hw' : G.Adj v w := G.mem_neighborFinset _ _ |>.mp hw
    obtain ⟨i,hv,hi⟩ := hEdge v w hw'
    have hwv := hw'.ne.symm
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩,
      Finset.mem_erase.mpr ⟨hwv,hi⟩⟩
  change (G.neighborFinset v).card ≤ _
  calc
    _ ≤ (T.biUnion N).card := Finset.card_le_card hSub
    _ ≤ ∑ i ∈ T, (N i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hIncident := (Finset.mem_filter.mp hi).2
      rw [show N i = (verts i).erase v from rfl,Finset.card_erase_of_mem hIncident]
      have := hThree i
      omega
    _ = _ := by simp [T,mul_comm]

/-- Bishop's uniform ball-area cap and the actual disjoint triangle
interiors bound all face incidences and the degree of the actual
one-skeleton at the same time. -/
theorem packed_filled_triangle_incidence {X : Type u} [MetricSpace X] [MeasurableSpace X]
    {I V : Type v} [Fintype I] [Fintype V]
    (area : Measure X) (G : SimpleGraph V) (verts : I → Finset V)
    (vertex : V → X) (face cell : I → Set X) (R a C : ℝ)
    (ha : 0 < a) (hC : 0 ≤ C)
    (hBox : ∀ x, area (ball x R) ≤ ENNReal.ofReal C)
    (hThree : ∀ i, (verts i).card ≤ 3)
    (hEdge : ∀ v w, G.Adj v w → ∃ i, v ∈ verts i ∧ w ∈ verts i)
    (hCell : ∀ i, MeasurableSet (cell i))
    (hDis : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (hMass : ∀ i, ENNReal.ofReal a ≤ area (cell i))
    (hContain : ∀ i v, v ∈ verts i → cell i ⊆ face i ∧ face i ⊆ ball (vertex v) R) :
    (∀ v, ((Finset.univ : Finset I).filter (fun i => v ∈ verts i)).card ≤ ⌈C/a⌉₊) ∧
      ∀ v, G.degree v ≤ 2 * ⌈C/a⌉₊ := by
  have hPack (v : V) : ((Finset.univ : Finset I).filter (fun i => v ∈ verts i)).card ≤ ⌈C/a⌉₊ := by
    apply selected_disjoint_cells_card_le _ area cell (ball (vertex v) R) ha hC hCell hDis _ hMass (hBox _)
    intro i hi
    obtain ⟨h₁,h₂⟩ := hContain i v (Finset.mem_filter.mp hi).2
    exact h₁.trans h₂
  exact ⟨hPack,fun v => (degree_le_twice_incident_triangle_count G verts hThree hEdge v).trans
    (Nat.mul_le_mul_left _ (hPack v))⟩

/-- Each filled center chosen in a triangle lies uniformly close to its
assigned vertex. Every actual disk meeting that triangle lies uniformly
close to its face anchor. The same disjoint central-disk packing gives
both bounds required in the N.1 cusp and support counts. -/
theorem packed_filled_cusp_assignments {X : Type u} [MetricSpace X] [MeasurableSpace X]
    {I : Type v} [Fintype I] {V : Type w} {n : ℕ}
    (area : Measure X) (assign : Fin n → V)
    (vertex : V → X) (center : Fin n → X) (anchor : I → X)
    (face : I → Set X) (disk : Fin n → Set X) (R r v C : ℝ) (hv : 0 < v) (hC : 0 ≤ C)
    (hBall : ∀ x, area (ball x (R+r+1)) ≤ ENNReal.ofReal C)
    (hAssigned : ∀ j, dist (center j) (vertex (assign j)) ≤ R)
    (hFace : ∀ i q, q ∈ face i → dist q (anchor i) ≤ R)
    (hCenter : ∀ j, center j ∈ disk j)
    (hDiam : ∀ j x y, x ∈ disk j → y ∈ disk j → dist x y ≤ r)
    (hMeas : ∀ j, MeasurableSet (disk j))
    (hDis : Pairwise (fun j k => Disjoint (disk j) (disk k)))
    (hMass : ∀ j, ENNReal.ofReal v ≤ area (disk j)) :
    (∀ p, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j=p)).card ≤ ⌈C/v⌉₊) ∧
      ∀ i, ((Finset.univ : Finset (Fin n)).filter (fun j => (face i ∩ disk j).Nonempty)).card ≤ ⌈C/v⌉₊ := by
  constructor
  · intro p
    apply selected_disjoint_cells_card_le _ area disk (ball (vertex p) (R+r+1))
      hv hC hMeas hDis _ hMass (hBall _)
    intro j hj x hx
    have h := hAssigned j
    rw [(Finset.mem_filter.mp hj).2] at h
    exact mem_ball.mpr (lt_of_le_of_lt ((dist_triangle x (center j) (vertex p)).trans
      (add_le_add (hDiam j x (center j) hx (hCenter j)) h)) (by linarith))
  · intro i
    apply selected_disjoint_cells_card_le _ area disk (ball (anchor i) (R+r+1))
      hv hC hMeas hDis _ hMass (hBall _)
    intro j hj x hx
    obtain ⟨q,hqF,hqD⟩ := (Finset.mem_filter.mp hj).2
    exact mem_ball.mpr (lt_of_le_of_lt ((dist_triangle x q (anchor i)).trans
      (add_le_add (hDiam j x q hx hqD) (hFace i q hqF))) (by linarith))

end WP.V5.Spectral.PlanarCutoffs
