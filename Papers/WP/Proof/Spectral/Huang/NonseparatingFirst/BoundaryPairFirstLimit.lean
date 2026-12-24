import Papers.WP.Proof.Spectral.Huang.NonseparatingFirst.NumericalFirstScalar
import Papers.WP.Proof.Volumes.MovingEdgeBoundaryVolume

/-! First coefficient of the original boundary-to-cusp ratio with two lengths. -/

noncomputable section
open Filter Set
open scoped Topology
namespace WP.V5.Spectral.NonseparatingFirstProof
open WP WP.BoundaryConvolution

def firstBoundaryPairQuotient (P : PsiTheory) (g n : ℕ) (x : ℝ) : ℝ :=
  boundaryVolumeModel P g (n + 2) (Fin.append (fun _ : Fin n => 0) (fun _ : Fin 2 => x)) /
    volumeModel P g (n + 2)

lemma first_boundary_pair_limit (P : PsiTheory) (n : ℕ) (x : ℝ) :
    Tendsto (fun g : ℕ => (g : ℝ) * (firstBoundaryPairQuotient P g n x - boundaryFactor 0 x ^ 2))
      atTop (𝓝 (∑' d : Fin 2 → ℕ,
        (-degreeCorrection (List.replicate n 0 ++ List.ofFn d) 0 / 2) *
          boundaryDegreeWeight 2 (fun _ => x) d)) := by
  let dlist (d : Fin 2 → ℕ) := List.replicate n 0 ++ List.ofFn d
  let u (d : Fin 2 → ℕ) := boundaryDegreeWeight 2 (fun _ => x) d
  let f (g : ℕ) (d : Fin 2 → ℕ) := (g : ℝ) * (profile P g (dlist d) 0 - 1) * u d
  have hd (d : Fin 2 → ℕ) : (dlist d).length = n + 2 := by simp [dlist]
  have hs (d : Fin 2 → ℕ) : ((dlist d).sum : ℝ) = ∑ j, (d j : ℝ) := by
    simp [dlist, List.sum_ofFn, Nat.cast_sum]
  have hlim (d : Fin 2 → ℕ) : Tendsto (fun g => f g d) atTop
      (𝓝 ((-degreeCorrection (dlist d) 0 / 2) * u d)) :=
    (actual_profile_genus_first_limit P (dlist d) (by rw [hd]; omega)).mul_const _
  obtain ⟨C, hC, hquadratic⟩ := quadratic_profile_all_markings_proof P (n + 2) (by omega)
  have hsum := (boundary_degree_quadratic_moment 2 (by omega) (fun _ => x)).1.mul_left C
  have h := tendsto_tsum_of_dominated_convergence hsum hlim (by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg d
    have hgp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have hu := boundaryDegreeWeight_nonneg 2 (fun _ => x) d
    obtain ⟨hmono, hb⟩ := hquadratic g hg (dlist d) (hd d) 0 ⟨le_rfl, y₀_pos.le⟩
    change ‖(g : ℝ) * (profile P g (dlist d) 0 - 1) * u d‖ ≤
      C * (boundaryProfileMoment d * u d)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hgp, abs_sub_comm,
      abs_of_nonneg hmono, abs_of_nonneg hu]
    have hmul := mul_le_mul_of_nonneg_left hb hgp.le
    have hreal : (g : ℝ) * (C * ((dlist d).sum : ℝ) * ((dlist d).sum + 1) / g) =
      C * ((dlist d).sum : ℝ) * ((dlist d).sum + 1) := by field_simp [hgp.ne']
    rw [hreal, hs] at hmul
    unfold boundaryProfileMoment
    simpa only [mul_assoc, Nat.cast_sum] using mul_le_mul_of_nonneg_right hmul hu)
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with g hg
  have hP (d : Fin 2 → ℕ) : 0 ≤ profile P g (dlist d) 0 ∧ profile P g (dlist d) 0 ≤ 1 := by
    have hs' : Stable g (dlist d).length := by rw [hd]; unfold Stable; omega
    exact (profile_monotone P g (dlist d) hs' 0 (by rw [hd]; omega)
      0 ⟨le_rfl, y₀_pos.le⟩).2
  have hu : Summable u := boundaryDegreeWeight_summable 2 (fun _ => x)
  have hpu : Summable (fun d : Fin 2 → ℕ => profile P g (dlist d) 0 * u d) := by
    apply hu.of_nonneg_of_le
    · exact fun d => mul_nonneg (hP d).1 (boundaryDegreeWeight_nonneg 2 (fun _ => x) d)
    · exact fun d => mul_le_of_le_one_left (boundaryDegreeWeight_nonneg 2 (fun _ => x) d) (hP d).2
  have he : (∑' d, u d) = boundaryFactor 0 x ^ 2 := by
    dsimp [u]
    rw [boundaryDegreeWeight_tsum]
    simp [Fin.prod_univ_two, pow_two]
  rw [show (fun d => f g d) = fun d => (g : ℝ) * (profile P g (dlist d) 0 * u d - u d) by
    funext d; dsimp [f]; ring, tsum_mul_left, hpu.tsum_sub hu, he]
  rw [firstBoundaryPairQuotient, boundaryVolumeModel_zero_prefix_div_eq_profile_tsum]

end WP.V5.Spectral.NonseparatingFirstProof
