import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshMass
import Papers.WP.Proof.Geometry.ActualCuspCutoff.BowditchFilledTriangulation
/-! Standard equilateral barycentric coordinates and physical face coverage. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

theorem reference_nonnegative (p : referenceTriangle) (j : Fin 3) :
    0 ≤ referenceBarycentric p.val j := by
  have h := p.property
  change p.val.1 ∈ Icc (0 : ℝ) (Real.sqrt 3 / 2) ∧
    p.val.2 ∈ Icc (p.val.1 / Real.sqrt 3) (1 - p.val.1 / Real.sqrt 3) at h
  fin_cases j
  · exact sub_nonneg.mpr (by linarith [h.2.2])
  · exact sub_nonneg.mpr h.2.1
  · exact div_nonneg (mul_nonneg (by norm_num) h.1.1) (Real.sqrt_nonneg _)

theorem reference_sum (p : referenceTriangle) : ∑ i, referenceBarycentric p.val i = 1 := by
  rw [Fin.sum_univ_three]
  simp [referenceBarycentric]
  ring

theorem reference_surjective (a : Fin 3 → ℝ) (ha : ∀ i, 0 ≤ a i) (ht : ∑ i, a i = 1) :
    ∃ p : referenceTriangle, referenceBarycentric p.val = a := by
  rw [Fin.sum_univ_three] at ht
  have hs : 0 < Real.sqrt 3 := by positivity
  let y := Real.sqrt 3 * a 2 / 2
  let x := a 1 + a 2 / 2
  have he : y / Real.sqrt 3 = a 2 / 2 := by unfold y; field_simp
  have hp : (y, x) ∈ referenceTriangle := by
    change y ∈ Icc (0 : ℝ) (Real.sqrt 3 / 2) ∧
      x ∈ Icc (y / Real.sqrt 3) (1 - y / Real.sqrt 3)
    rw [he]
    unfold x y
    refine ⟨⟨by have := ha 2; positivity, ?_⟩, ?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_left (show a 2 ≤ 1 by linarith [ha 0, ha 1]) hs.le]
    · linarith [ha 1]
    · linarith [ha 0]
  refine ⟨⟨(y, x), hp⟩, funext fun i => ?_⟩
  fin_cases i
  · change 1 - x - y / Real.sqrt 3 = a 0
    rw [he]
    unfold x
    linarith
  · change x - y / Real.sqrt 3 = a 1
    rw [he]
    unfold x
    ring
  · change 2 * y / Real.sqrt 3 = a 2
    unfold y
    field_simp

theorem reference_convex {f : Fin 3 → ℂ} (h : (0 : ℂ) ∈ convexHull ℝ (range f)) :
    ∃ p : referenceTriangle, ∑ j, referenceBarycentric p.val j • f j = 0 := by
  rw [convexHull_range_eq_exists_affineCombination] at h
  obtain ⟨s, w, hw, ht, he⟩ := h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ ht] at he
  let a := fun i => if i ∈ s then w i else 0
  have ha : ∀ i, 0 ≤ a i := fun i => by
    unfold a
    split
    · exact hw _ (by assumption)
    · exact le_rfl
  have hsum : ∑ i, a i = 1 := by
    simp only [a, Finset.sum_ite_mem, Finset.univ_inter, ht]
  obtain ⟨p, hp⟩ := reference_surjective a ha hsum
  refine ⟨p, ?_⟩
  rw [hp]
  simpa only [a, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using he

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

variable [Fintype V] {T S : N.Face w} {a b : V → ℝ}

namespace Face

variable (T : N.Face w)

omit [Fintype V] in
theorem weight (p : referenceTriangle) (j : Fin 3) :
    faceVertexWeight T.vertex p.val (T.vertex j) = referenceBarycentric p.val j := by
  simp [faceVertexWeight, T.injective.eq_iff]

omit [Fintype V] in
theorem weight_outside (p : referenceTriangle) (hi : i ∉ T.set) :
    faceVertexWeight T.vertex p.val i = 0 := by
  have hn (j : Fin 3) : T.vertex j ≠ i := fun h => hi (T.mem_iff.mpr ⟨j, h⟩)
  simp [faceVertexWeight, hn]

theorem mass (p : referenceTriangle) : Mass T (faceVertexWeight T.vertex p.val) := by
  refine ⟨fun i => ?_, ?_, fun _ hi => T.weight_outside p hi⟩
  · by_cases hi : i ∈ T.set
    · obtain ⟨j, rfl⟩ := T.mem_iff.mp hi
      rw [T.weight]
      exact reference_nonnegative _ _
    · exact (T.weight_outside p hi).ge
  · classical
    rw [← Finset.sum_subset (Finset.subset_univ T.set)
      (show ∀ i ∈ Finset.univ, i ∉ T.set → faceVertexWeight T.vertex p.val i = 0
        from fun _ _ hi => T.weight_outside p hi), ← T.card_image,
      Finset.sum_image T.injective.injOn]
    simp_rw [T.weight]
    exact reference_sum _

theorem chart_moment (p : referenceTriangle) (x : X) :
    N.moment (faceVertexWeight T.vertex p.val) x =
      ∑ j, referenceBarycentric p.val j • N.chart x (T.vertex j) := by
  rw [(T.mass p).moment_vertices, Fin.sum_univ_three]
  simp_rw [T.weight]

end Face

variable [CompactSpace X] [Nonempty X]

theorem cover_surface (hw : Good w) (hs : N.protectedSites w) (x : X) :
    ∃ T : N.Face w, ∃ p : referenceTriangle,
      N.minimum (faceVertexWeight T.vertex p.val) = x := by
  obtain ⟨T, hr, hu⟩ := convex_cover hw hs x
  obtain ⟨p, hp⟩ := reference_convex hu
  exact ⟨T, p, (T.mass p).minimum_eq hw hr ((T.chart_moment p x).trans hp)⟩

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
