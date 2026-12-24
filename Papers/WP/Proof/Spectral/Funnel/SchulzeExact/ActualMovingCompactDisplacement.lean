import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UniformLiteralCutoffChart

/-! Compact physical lifts retain a uniform displacement gap for the
original moving deck group. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open WP.V5.Task2.CriticalMoving WP.Geometry.HyperbolicModel
open scoped MatrixGroups UpperHalfPlane NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The actual varying deck action has a common positive displacement
gap on an arbitrary fixed compact set of original physical lifts. -/
theorem exists_local_original_compact_displacement_gap
    (s₀ : ℝ≥0) (K : Set ℍ) (hK : IsCompact K) :
    ∃ ε > (0 : ℝ), ∀ᶠ s : ℝ≥0 in 𝓝 s₀,
      ∀ x ∈ K, ∀ g : sourceGroup s, g ≠ 1 → ε ≤ dist x ((g : SL(2, ℝ)) • x) := by
  classical
  choose r hr hChart using fun x : ℍ => exists_uniform_literal_cutoff_chart s₀ x
  let U (x : ℍ) := ball x (r x / 2)
  have hU (x : ℍ) : IsOpen (U x) := isOpen_ball
  have hCover : K ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hr x))⟩
  obtain ⟨J,hJ⟩ := hK.elim_finite_subcover U hU hCover
  let A := insert (1 : ℝ) ((fun x : ℍ => r x / 2) '' (↑J : Set ℍ))
  have hA : A.Finite := (J.finite_toSet.image _).insert _
  have hPos (v : ℝ) (hv : v ∈ A) : 0 < v := by
    rcases mem_insert_iff.mp hv with rfl | ⟨i,_,rfl⟩
    · exact zero_lt_one
    · exact half_pos (hr i)
  obtain ⟨ε,hε⟩ := hA.isCompact.exists_isLeast ⟨1,mem_insert _ _⟩
  have hBound (i : ℍ) (hi : i ∈ J) : ε ≤ r i / 2 := hε.2 (Or.inr (mem_image_of_mem _ hi))
  refine ⟨ε,hPos ε hε.1,?_⟩
  have hNear := (eventually_all_finset J).mpr (fun i _ => hChart i)
  filter_upwards [hNear] with s hs
  let : IsCancelSMul (sourceGroup s) ℍ := literalNormalSourceFamily.free s
  intro x hx g hg
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hJ hx)
  change dist x i < r i / 2 at hxi
  by_contra! hSmall
  let y := (g : SL(2, ℝ)) • x
  have hx' : x ∈ closedBall i (r i) := mem_closedBall.mpr (by linarith [hr i])
  have hy' : y ∈ closedBall i (r i) := by
    rw [mem_closedBall]
    have hDi := dist_triangle y x i
    have hxy : dist y x < r i / 2 := by rw [dist_comm]; exact hSmall.trans_le (hBound i hi)
    linarith
  exact hg (IsCancelSMul.eq_one_of_smul ((hs i hi).1 hx' hy'
    (OrbitSurface.projection_smul (sourceGroup s) g x).symm).symm)

end WP.V5.Spectral.SchulzeExact
