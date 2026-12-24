import Papers.WP.Proof.Geometry.Bridge

/-! The componentwise orbifold normalization in Appendix O. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Spectral
open WP.External Finset
open scoped Classical

universe u v

private theorem one_boundary_degree_tuples :
    degreeTuples 1 1 = {fun _ => 0, fun _ => 1} := by
  ext d
  have hsum : (∑ i : Fin 1, d i) = d 0 := Fin.sum_univ_one _
  constructor
  · intro hd
    have h := (mem_filter.mp hd).2
    rw [hsum] at h
    change d 0 ≤ 1 at h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with hz | ho
    · have e : d = fun _ => 0 := funext fun i => by simpa [Fin.eq_zero i] using hz
      simp [e]
    · have e : d = fun _ => 1 := funext fun i => by simpa [Fin.eq_zero i] using ho
      simp [e]
  · intro hd
    rcases mem_insert.mp hd with e | e
    · subst d
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(fun _ => 0), mem_univ _, rfl⟩, ?_⟩
      norm_num [WP.dimension]
    · rw [mem_singleton] at e
      subst d
      refine mem_filter.mpr ⟨mem_image.mpr ⟨(fun _ => 1), mem_univ _, rfl⟩, ?_⟩
      norm_num [WP.dimension]

private theorem torus_bracket_zero (P : PsiTheory) :
    mixedBracket P 1 [0] = Real.pi ^ 2 / 12 := by
  have h := mixed_transform P 1 [0] (by decide) (by decide)
  rw [show deficit 1 [0] = 1 by decide] at h
  norm_num [backgrounds_one, backgroundDegrees, List.finRange_succ, pure, oddFactorial,
    Finset.prod_range_succ, Fin.prod_univ_one, psi_1_0_2] at h
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hp] at h
  linarith

private theorem torus_bracket_one (P : PsiTheory) :
    mixedBracket P 1 [1] = 1 / 2 := by
  have h := mixed_transform P 1 [1] (by decide) (by decide)
  rw [show deficit 1 [1] = 0 by decide] at h
  norm_num [backgrounds_zero, backgroundDegrees, pure, oddFactorial,
    Finset.prod_range_succ, Fin.prod_univ_one, P.base₁] at h
  linarith

/-- The volume of the actual genus-one piece with one geodesic boundary, in
the full orbifold convention used in the rooted integration formula. -/
theorem original_one_holed_torus_orbifold_volume {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (L : Fin 1 → ℝ) (hL : ∀ i, 0 ≤ L i) :
    wpVolume G 1 1 L = (4 * Real.pi ^ 2 + (L 0) ^ 2) / 48 := by
  rw [Geometry.wpVolume_eq_boundaryVolumeModel P G 1 1 L (by decide) hL]
  unfold boundaryVolumeModel
  rw [one_boundary_degree_tuples, sum_insert]
  · simp only [sum_singleton, List.ofFn_succ, List.ofFn_zero, Fin.prod_univ_one]
    rw [torus_bracket_zero, torus_bracket_one]
    norm_num; ring
  · intro h
    have ev := congrFun (mem_singleton.mp h) (0 : Fin 1)
    norm_num at ev

end WP.V5.Spectral
