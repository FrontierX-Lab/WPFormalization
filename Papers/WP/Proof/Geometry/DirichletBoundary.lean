import Papers.WP.Proof.Geometry.HyperbolicDirichletInteriors
import Papers.WP.Proof.Geometry.SemiIdealBoundary
import Papers.WP.Proof.Geometry.HyperbolicMeasure

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric MeasureTheory
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.Geometry.HyperbolicDirichlet

/-- Genuine nontrivial Euclidean circles or vertical lines have zero original
Poincare area. No homeomorphism is used to transport nullity. -/
theorem volume_quadratic_zero (A B C : ℝ) (hAB : A ≠ 0 ∨ B ≠ 0) :
    volume {z : ℍ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C = 0} = 0 := by
  by_cases hA : A = 0
  · have hB : B ≠ 0 := hAB.resolve_left (not_not.mpr hA)
    apply measure_mono_null ?_ (volume_vertical_line (-C / B))
    intro z hz
    change z.re = -C / B
    apply (eq_div_iff hB).mpr
    simp only [hA, zero_mul, zero_add] at hz
    change B * z.re + C = 0 at hz
    nlinarith only [hz]
  · by_cases hs : ({z : ℍ | A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C = 0}).Nonempty
    · obtain ⟨z₀, hz₀⟩ := hs
      let c := -B / (2 * A)
      let R := Real.sqrt ((z₀.re - c) ^ 2 + z₀.im ^ 2)
      have hc : 2 * A * c = -B := by dsimp only [c]; field_simp
      have hR : R ^ 2 = (z₀.re - c) ^ 2 + z₀.im ^ 2 :=
        Real.sq_sqrt (by positivity)
      apply measure_mono_null ?_ (volume_semicircle c R (Real.sqrt_nonneg _))
      intro z hz
      change (z.re - c) ^ 2 + z.im ^ 2 = R ^ 2
      rw [hR]
      have he : A * (((z.re - c) ^ 2 + z.im ^ 2) -
          ((z₀.re - c) ^ 2 + z₀.im ^ 2)) = 0 := by
        calc
          _ = (A * (z.re ^ 2 + z.im ^ 2) + B * z.re + C) -
              (A * (z₀.re ^ 2 + z₀.im ^ 2) + B * z₀.re + C) -
              (2 * A * c + B) * (z.re - z₀.re) := by ring
          _ = 0 := by rw [hz, hz₀, hc]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hA)
    · rw [Set.not_nonempty_iff_eq_empty.mp hs, measure_empty]

theorem volume_distance_bisector (o q : ℍ) (hne : o ≠ q) :
    volume {z : ℍ | dist z o = dist z q} = 0 := by
  have hAB : q.im - o.im ≠ 0 ∨ 2 * (o.im * q.re - q.im * o.re) ≠ 0 := by
    by_cases hA : q.im = o.im
    · right
      intro hB
      have hre : o.re = q.re := by rw [hA] at hB; nlinarith [o.im_pos]
      exact hne (UpperHalfPlane.ext_re_im hre hA.symm)
    · exact Or.inl (sub_ne_zero.mpr hA)
  apply measure_mono_null ?_ (volume_quadratic_zero _ _
    (q.im * (o.re ^ 2 + o.im ^ 2) - o.im * (q.re ^ 2 + q.im ^ 2)) hAB)
  intro z hz
  have hp := distancePolynomial_eq_zero_of_dist_eq o q z hz
  rwa [distancePolynomial_expand] at hp

/-- Strict comparison with every nonidentity real orbit point is sufficient
for interior membership because the actual constraints are locally finite. -/
theorem mem_interior_of_strict_comparisons (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) (hz : ∀ γ : Γ, γ ≠ 1 → dist z o < dist z (γ • o)) :
    z ∈ interior (dirichletCell Γ o) := by
  classical
  let R := dist z o + 1
  let F := (localMovers Γ o R).erase 1
  let U : Set ℍ := ball o R ∩ ⋂ γ : F, {w : ℍ | dist w o < dist w ((γ : Γ) • o)}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_iInter_of_finite (fun _ =>
    isOpen_lt (by fun_prop) (by fun_prop)))
  have hzU : z ∈ U := by
    refine ⟨by change dist z o < dist z o + 1; linarith, ?_⟩
    exact mem_iInter.mpr (fun γ => hz γ (Finset.mem_erase.mp γ.property).1)
  have hUD : U ⊆ dirichletCell Γ o := by
    intro w hw
    apply (mem_dirichletCell_iff_local Γ o w R (ball_subset_closedBall hw.1)).mpr
    intro γ hγ
    by_cases he : γ = 1
    · subst γ
      simp
    · have hm : γ ∈ F := Finset.mem_erase.mpr ⟨he,
        by simpa only [mem_localMovers, boundedMovers, mem_ofPred_eq] using hγ⟩
      exact (mem_iInter.mp hw.2 ⟨γ, hm⟩).le
  exact interior_maximal hUD hU hzU

/-- The exact frontier consists of the actual cell points on at least one
nonidentity orbit bisector. Local finiteness proves the forward direction. -/
theorem frontier_dirichletCell_eq (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) :
    frontier (dirichletCell Γ o) = dirichletCell Γ o ∩
      ⋃ γ : {γ : Γ // γ ≠ 1}, {z : ℍ | dist z o = dist z ((γ : Γ) • o)} := by
  ext z
  rw [(isClosed_dirichletCell Γ o).frontier_eq]
  constructor
  · rintro ⟨hzD, hzI⟩
    refine ⟨hzD, ?_⟩
    by_contra hn
    apply hzI
    apply mem_interior_of_strict_comparisons Γ o z
    intro γ hγ
    apply lt_of_le_of_ne (hzD γ)
    intro he
    exact hn (mem_iUnion.mpr ⟨⟨γ, hγ⟩, he⟩)
  · rintro ⟨hzD, hzB⟩
    refine ⟨hzD, ?_⟩
    intro hzI
    obtain ⟨γ, he⟩ := mem_iUnion.mp hzB
    have hne : o ≠ (γ : Γ) • o := by
      intro heq
      exact γ.property (IsCancelSMul.eq_one_of_smul heq.symm)
    have hsub : dirichletCell Γ o ⊆ {w : ℍ | dist w o ≤ dist w ((γ : Γ) • o)} :=
      fun _ hw => hw γ
    have hs := interior_distance_le_strict o ((γ : Γ) • o) z hne (interior_mono hsub hzI)
    exact (ne_of_lt hs) he

theorem volume_frontier_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) : volume (frontier (dirichletCell Γ o)) = 0 := by
  rw [frontier_dirichletCell_eq]
  apply measure_mono_null inter_subset_right
  apply measure_iUnion_null
  intro γ
  apply volume_distance_bisector
  intro he
  exact γ.property (IsCancelSMul.eq_one_of_smul he.symm)

theorem dirichletCell_ae_interior (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (o : ℍ) : dirichletCell Γ o =ᵐ[volume] interior (dirichletCell Γ o) := by
  apply (ae_le_set.mpr ?_).antisymm interior_subset.eventuallySubset
  rw [← (isClosed_dirichletCell Γ o).frontier_eq]
  exact volume_frontier_dirichletCell Γ o

end WP.Geometry.HyperbolicDirichlet
