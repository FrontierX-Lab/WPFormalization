import Papers.WP.Proof.Statements.V5.HigherOrder.NumericalStatements
import Papers.WP.Proof.Analysis.BesselDictionary
import Papers.WP.Proof.Geometry.Bridge
import Papers.WP.Proof.Volumes.BoundaryPolynomial
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseGeometry

/-! Uniform ratios and the one-boundary normalization on the common WP moduli spaces. -/

namespace WP

open Filter V5.Task2.HigherOrder
open scoped _root_.Topology
open AlgebraicGeometry.MarkedCurves.StableReal.Joint (measuredCusp)
open AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
  (jointGeometry jointTheory joint_identifier)

theorem actual_theorem_one_three :
    (∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g : ℕ, G ≤ g →
      (∀ n : ℕ,
        |(measuredCusp g n / measuredCusp (g-1) (n+2)) / profileB ((n:ℝ)/g) - 1| ≤ C/g ∧
        |(measuredCusp g (n+1) / (2*(g:ℝ)*measuredCusp g n)) / profileC ((n:ℝ)/g) - 1| ≤ C/g) ∧
      (∀ n : ℕ, 1 ≤ n →
        |measuredCusp g n ^ 2 / (measuredCusp g (n-1)*measuredCusp g (n+1)) - 1| ≤ C/g)) ∧
    (∀ gs ns : ℕ → ℕ, Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      Tendsto (fun m => (measuredCusp (gs m) (ns m) / measuredCusp (gs m-1) (ns m+2)) /
        (Real.pi^2 / (3*Real.sqrt 5*firstJ₀Zero) * Real.sqrt ((ns m:ℝ)/(gs m:ℝ))))
          atTop (𝓝 1) ∧
      Tendsto (fun m =>
        (measuredCusp (gs m) (ns m+1) / (2*(gs m:ℝ)*measuredCusp (gs m) (ns m))) /
          (Real.pi^2 / xCritical * ((ns m:ℝ)/(gs m:ℝ)))) atTop (𝓝 1)) := by
  have he (g n : ℕ) (hs : Stable g n) : volumeModel jointTheory g n = measuredCusp g n := by
    rw [← joint_identifier.2.2.2.2.2.1,
      Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n hs]
  have hb (g n : ℕ) (hg : 2 ≤ g) :
      volumeB jointTheory g n = measuredCusp g n / measuredCusp (g-1) (n+2) := by
    rw [volumeB, he g n (by unfold Stable; omega), he (g-1) (n+2) (by unfold Stable; omega)]
  have hc (g n : ℕ) (hg : 2 ≤ g) :
      volumeC jointTheory g n = measuredCusp g (n+1) / (2*(g:ℝ)*measuredCusp g n) := by
    rw [volumeC, he g n (by unfold Stable; omega), he g (n+1) (by unfold Stable; omega)]
  obtain ⟨⟨C,hC,G,hG,hr⟩,ht⟩ := volume_ratios_complete jointTheory
  constructor
  · refine ⟨C,hC,G,hG,fun g hg => ?_⟩
    have hg₂ := hG.trans hg
    constructor
    · intro n
      rw [← hb g n hg₂, ← hc g n hg₂]
      exact (hr g hg).1 n
    · intro n hn
      have hd := (hr g hg).2 n hn
      rw [volumeD, he g n (by unfold Stable; omega), he g (n-1) (by unfold Stable; omega),
        he g (n+1) (by unfold Stable; omega)] at hd
      exact hd
  · intro gs ns hgs hns
    obtain ⟨h₁,h₂⟩ := ht gs ns hgs hns
    have hj : 2 * Real.sqrt y₀ = firstJ₀Zero := by
      rw [y₀_eq_firstJ0Zero, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq firstJ0Zero_pos.le,
        show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
      ring
    rw [hj] at h₁
    constructor
    · apply h₁.congr'
      filter_upwards [hgs.eventually (eventually_ge_atTop 2)] with m hm
      rw [hb _ _ hm]
    · apply h₂.congr'
      filter_upwards [hgs.eventually (eventually_ge_atTop 2)] with m hm
      rw [hc _ _ hm]

/-- The coefficients in the adjacent-degree ratios have the original factorial normalization. -/
theorem actual_one_boundary_volume (g : ℕ) (hg : 1 ≤ g) (L : ℝ) (hL : 0 ≤ L) :
    External.wpVolume jointGeometry g 1 (fun _ => L) =
      ∑ k ∈ Finset.range (3*g-2+1), boundaryA jointTheory g k * L^(2*k)/(2*k+1).factorial := by
  have hs : Stable g 1 := by unfold Stable; omega
  have hN : dimension g 1 = 3*g-2 := by unfold dimension; omega
  rw [Geometry.wpVolume_eq_boundaryVolumeModel jointTheory jointGeometry g 1 _ hs (fun _ => hL)]
  unfold boundaryVolumeModel
  apply Finset.sum_bij (fun d _ => d 0)
  · intro d hd
    have h := (mem_degreeTuples_iff g 1 d).1 hd
    simpa only [Finset.mem_range, Nat.lt_succ_iff] using
      (show d 0 ≤ 3*g-2 by simpa only [Fin.sum_univ_one, hN] using h)
  · intro d hd e he hde
    funext i
    exact (Subsingleton.elim i (0 : Fin 1)).symm ▸ hde
  · intro k hk
    refine ⟨fun _ => k, ?_, rfl⟩
    apply (mem_degreeTuples_iff g 1 _).2
    simpa only [Fin.sum_univ_one, hN] using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  · intro d hd
    simp only [Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, boundaryA, bracketB]
    field_simp

end WP
