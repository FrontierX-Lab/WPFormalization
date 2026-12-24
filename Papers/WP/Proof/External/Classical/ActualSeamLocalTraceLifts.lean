import Papers.WP.Proof.External.Classical.ActualSeamsFromLocalTraceLaws

/-! Local lifts in SL₂ give both the triangle and the flip identities.
The torus commutator has the negative peripheral trace. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open Matrix FourCusp
open scoped MatrixGroups

theorem oneBoundary_matrix_fricke (A B : SL(2, ℝ)) :
    trace A.val ^ 2 + trace B.val ^ 2 + trace (A * B).val ^ 2 -
      trace A.val * trace B.val * trace (A * B).val =
      2 + trace (A * B * A⁻¹ * B⁻¹).val := by
  have h : B.val.det * trace A.val ^ 2 + A.val.det * trace B.val ^ 2 +
      trace (A.val * B.val) ^ 2 - trace A.val * trace B.val * trace (A.val * B.val) =
      2 * A.val.det * B.val.det + trace (A.val * B.val * A.val.adjugate * B.val.adjugate) := by
    rw [det_fin_two, det_fin_two]
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
    ring
  rw [A.property, B.property, one_mul, one_mul, mul_one, mul_one] at h
  exact h

theorem oneBoundary_matrix_exchange (A B : SL(2, ℝ)) :
    trace (A * B).val + trace (A * B⁻¹).val = trace A.val * trace B.val := by
  change trace (A.val * B.val) + trace (A.val * B.val.adjugate) = _
  simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two]
  ring

variable {V : Type*} {N : V → V → Prop} {f : V → ℝ}

/-- The torus data on each pair of adjacent triangles consist only of
two generators, their products and their peripheral commutator. -/
def torusLocalLifts (L : ℝ) (t : V → ℝ) (N : V → V → Prop) : Prop :=
  ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
    ∃ A B : SL(2, ℝ), trace A.val = t x ∧ trace B.val = t y ∧
      trace (A * B).val = t z ∧ trace (A * B⁻¹).val = t w ∧
      trace (A * B * A⁻¹ * B⁻¹).val = -physicalCuspTrace L

theorem torusLocalLifts.triangle (G : TraceNetwork N f) {L : ℝ} {t : V → ℝ}
    (h : torusLocalLifts L t N) {z x y} (u : Triangle N z x y) :
    t x ^ 2 + t y ^ 2 + t z ^ 2 - t x * t y * t z = 2 - physicalCuspTrace L := by
  obtain ⟨w, ne, v, _⟩ := G.exchange u
  obtain ⟨A, B, hx, hy, hz, _, he⟩ := h u v ne.symm
  simpa only [hx, hy, hz, he, sub_eq_add_neg] using oneBoundary_matrix_fricke A B

theorem torusLocalLifts.flip {L : ℝ} {t : V → ℝ} (h : torusLocalLifts L t N)
    {z x y w} (u : Triangle N z x y) (v : Triangle N w x y) (ne : z ≠ w) :
    t z + t w = t x * t y := by
  obtain ⟨A, B, hx, hy, hz, hw, _⟩ := h u v ne
  simpa only [hx, hy, hz, hw] using oneBoundary_matrix_exchange A B

/-- The four-marked companion is the product with the conjugated third
peripheral. The label is unchanged by this move. -/
def fourLocalLifts (L : Fin 4 → ℝ) (j : V → Fin 3) (l : V → ℝ)
    (N : V → V → Prop) : Prop :=
  ∀ {z x y w}, Triangle N z x y → Triangle N w x y → z ≠ w →
    j w = j z ∧ ∃ A B C : SL(2, ℝ),
      trace A.val = physicalCuspTrace (L 0) ∧
      trace B.val = physicalCuspTrace (L (j x).succ) ∧
      trace (A * B * C).val = physicalCuspTrace (L (j y).succ) ∧
      trace C.val = physicalCuspTrace (L (j z).succ) ∧
      separatingTrace A B = physicalCuspTrace (l x) ∧
      separatingTrace B C = physicalCuspTrace (l y) ∧
      separatingTrace A C = physicalCuspTrace (l z) ∧
      otherSeparatingTrace A B C = physicalCuspTrace (l w)

theorem fourLocalLifts.laws (G : TraceNetwork N f) {L : Fin 4 → ℝ} {j : V → Fin 3}
    {l : V → ℝ} (h : fourLocalLifts L j l N) (pos : ∀ v, 0 < l v) :
    FourBoundary.PhysicalLaws L j l N := by
  refine ⟨pos, ?_, ?_⟩
  · intro z x y u
    obtain ⟨w, ne, v, _⟩ := G.exchange u
    obtain ⟨_, A, B, C, ha, hb, hd, hc, hx, hy, hz, _⟩ := h u v ne.symm
    have H := FourBoundary.matrix_boundary_fricke A B C
    rw [ha, hb, hd, hc, hx, hy, hz] at H
    exact H
  · intro z x y w u v ne
    obtain ⟨hj, A, B, C, ha, hb, hd, hc, hx, hy, hz, hw⟩ := h u v ne
    have H := FourBoundary.matrix_boundary_exchange A B C
    rw [ha, hb, hd, hc, hx, hy, hz, hw] at H
    exact ⟨hj, H⟩

end WP.V5.GenuineChildCut
