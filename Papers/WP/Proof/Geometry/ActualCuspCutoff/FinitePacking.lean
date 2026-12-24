import Papers.WP.Proof.Geometry.ActualCuspCutoff.EffectiveResistance

/-! The counting steps for the bounded-geometry triangulation in
Appendix N.3. All triangles and cusp labels are retained, with their
actual finite multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped Classical BigOperators ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

universe u v w

/-- A label mapped to a failing vertex contributes once. A bound on the
actual fiber cardinal controls the complete number of failing labels. -/
theorem bad_label_card_le_failing_vertices {V : Type u} {n K : ℕ} (assign : Fin n → V)
    (badVertex : Finset V) (actualBad : Finset (Fin n))
    (hbad : ∀ j ∈ actualBad, assign j ∈ badVertex)
    (hassign : ∀ v : V, ((Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)).card ≤ K) :
    actualBad.card ≤ K * badVertex.card := by
  let fiber (v : V) := (Finset.univ : Finset (Fin n)).filter (fun j => assign j = v)
  have hsub : actualBad ⊆ badVertex.biUnion fiber := by
    intro j hj
    exact Finset.mem_biUnion.mpr ⟨assign j,hbad j hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  calc
    _ ≤ (badVertex.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ badVertex, (fiber v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ badVertex, K := Finset.sum_le_sum (fun v _ => hassign v)
    _ = _ := by simp [Finset.sum_const,mul_comm]

/-- Disjoint measurable cell interiors each cost their full uniform lower
area in any region containing them. Applies to triangles or central cusp
disks in one enclosing metric ball. -/
theorem finite_disjoint_cell_count {U : Type u} [MeasurableSpace U] {I : Type v} [Fintype I]
    (μ : Measure U) (cell : I → Set U) (region : Set U) (a : ℝ)
    (hmeas : ∀ i, MeasurableSet (cell i))
    (hdis : Pairwise (fun i j => Disjoint (cell i) (cell j))) (hsub : ∀ i, cell i ⊆ region)
    (hmass : ∀ i, ENNReal.ofReal a ≤ μ (cell i)) :
    (Fintype.card I : ℝ≥0∞) * ENNReal.ofReal a ≤ μ region := by
  calc
    _ = ∑ _i : I, ENNReal.ofReal a := by simp
    _ ≤ ∑ i : I, μ (cell i) := Finset.sum_le_sum (fun i _ => hmass i)
    _ = μ (⋃ i, cell i) := by rw [measure_iUnion hdis hmeas,tsum_fintype]
    _ ≤ _ := measure_mono (iUnion_subset hsub)

/-- The vertex count is bounded by the actual total area of the modified
surface, using area of disjoint triangle interiors and three incidences
per triangle. No root-law or volume estimate enters this comparison. -/
theorem vertex_card_le_triangle_area {U : Type u} [MeasurableSpace U]
    {I : Type v} [Fintype I] {V : Type w} [Fintype V]
    (μ : Measure U) (cell : I → Set U) (verts : I → Finset V) (a : ℝ) (ha : 0 < a)
    (hmeas : ∀ i, MeasurableSet (cell i)) (hdis : Pairwise (fun i j => Disjoint (cell i) (cell j)))
    (hmass : ∀ i, ENNReal.ofReal a ≤ μ (cell i))
    (hcover : ∀ v, ∃ i, v ∈ verts i) (hthree : ∀ i, (verts i).card ≤ 3) :
    (Fintype.card V : ℝ≥0∞) ≤ ENNReal.ofReal (3/a) * μ univ := by
  have hvertices : (Finset.univ : Finset V) = (Finset.univ : Finset I).biUnion verts := by
    ext v
    constructor
    · intro _
      obtain ⟨i,hi⟩ := hcover v
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩
    · exact fun _ => Finset.mem_univ _
  have hc : Fintype.card V ≤ 3 * Fintype.card I := by
    calc
      _ = ((Finset.univ : Finset I).biUnion verts).card := by rw [←hvertices,Finset.card_univ]
      _ ≤ ∑ i : I, (verts i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : I, 3 := Finset.sum_le_sum (fun i _ => hthree i)
      _ = _ := by simp [Finset.sum_const,Finset.card_univ,mul_comm]
  have harea := finite_disjoint_cell_count μ cell univ a hmeas hdis (fun _ => subset_univ _) hmass
  have ha' := ENNReal.ofReal_pos.mpr ha
  calc
    _ ≤ (3:ℝ≥0∞) * Fintype.card I := by exact_mod_cast hc
    _ = (ENNReal.ofReal (3/a)) * ((Fintype.card I : ℝ≥0∞) * ENNReal.ofReal a) := by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_inv_of_pos ha]
      have h : ENNReal.ofReal (3:ℝ) = 3 := by norm_num
      rw [h]
      calc
        _ = 3*(Fintype.card I : ℝ≥0∞) * ((ENNReal.ofReal a)⁻¹*ENNReal.ofReal a) := by
          rw [ENNReal.inv_mul_cancel ha'.ne' ENNReal.ofReal_ne_top,mul_one]
        _ = _ := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl harea

end WP.V5.Spectral.PlanarCutoffs
