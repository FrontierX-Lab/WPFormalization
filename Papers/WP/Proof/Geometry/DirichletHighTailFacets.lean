import Papers.WP.Proof.Geometry.HighTailDistanceBounds
import Papers.WP.Proof.Geometry.ParabolicNeighbourStrip

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- The original cell on a sufficiently high actual cusp tail is cut out by
finitely many original deck comparisons. The true height maximum and gap are
produced from the actual core and action, not supplied as additional premises. -/
theorem exists_dirichlet_high_tail_facets (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ (1 / 8))
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    ∃ Y : ℝ, |q| / (2 * Real.sinh (1 / 8)) < Y ∧ ∃ Fhigh : Finset Γ,
      ∀ z : ℍ, Y < (P⁻¹ • z).im →
        (z ∈ dirichletCell Γ o ↔ ∀ a ∈ Fhigh, dist z o ≤ dist z (a • o)) := by
  classical
  obtain ⟨F, hF, _, M, b, hb, hbM, hyoM, δ, hδ, _, hall⟩ :=
    exists_actual_high_window_gap Γ o ho γ hγ P q hq hform
  let cut := |q| / (2 * Real.sinh (1 / 8))
  by_cases hM : M = (P⁻¹ • o).im
  · rw [hM] at hbM hyoM hall
    let A := (P⁻¹ • o).im * ((|q| / 2) ^ 2 + (P⁻¹ • o).im ^ 2)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    let Y := max cut (1 + A / δ) + 1
    have hY : cut < Y := by dsimp only [Y]; linarith [le_max_left cut (1 + A / δ)]
    refine ⟨Y, hY, highTailFacets γ F, ?_⟩
    intro z hz
    constructor
    · exact fun h a _ => h a
    · intro hf
      have hx := frame_strip_of_finite_comparisons Γ P γ q hq hform o z F hf
      have hquad : A < δ * (P⁻¹ • z).im ^ 2 := ratio_lt_square A δ _ hA hδ
        (by dsimp only [Y] at hz; linarith [le_max_right cut (1 + A / δ)])
      intro a
      apply (dist_le_iff_in_frame P z o (a • o)).mpr
      by_cases hs : (P⁻¹ • (a • o)).im = (P⁻¹ • o).im
      · by_cases hnear : |(P⁻¹ • (a • o)).re - (P⁻¹ • o).re| ≤ |q|
        · have hm := mem_highTailFacets_of_near_high_site Γ P γ q hq hform o F hF a
            (by rw [hs]; linarith [(P⁻¹ • o).im_pos]) hnear
          exact (dist_le_iff_in_frame P z o (a • o)).mp (hf a hm)
        · exact dist_le_far_same_height _ _ _ |q| hs hx (le_of_lt (lt_of_not_ge hnear))
      · exact dist_le_lower_height _ _ _ |q| δ (abs_nonneg q) hδ ((hall a).2 hs) hx hquad.le
  · have hMgt : (P⁻¹ • o).im < M := lt_of_le_of_ne hyoM (Ne.symm hM)
    let A := (P⁻¹ • o).im * ((3 * |q| / 2) ^ 2 + M ^ 2)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    let Y := max cut (1 + A / (M - (P⁻¹ • o).im)) + 1
    have hY : cut < Y := by
      dsimp only [Y]
      linarith [le_max_left cut (1 + A / (M - (P⁻¹ • o).im))]
    refine ⟨Y, hY, highTailFacets γ F, ?_⟩
    intro z hz
    constructor
    · exact fun h a _ => h a
    · intro hf
      have hx := frame_strip_of_finite_comparisons Γ P γ q hq hform o z F hf
      have hquad : A < (M - (P⁻¹ • o).im) * (P⁻¹ • z).im ^ 2 :=
        ratio_lt_square A _ _ hA (sub_pos.mpr hMgt)
          (by dsimp only [Y] at hz
              linarith [le_max_right cut (1 + A / (M - (P⁻¹ • o).im))])
      have hbwin : b ∈ highWindowSites Γ P q o := by rw [← hF]; exact hb
      have hstrict := dist_higher_height_lt (P⁻¹ • z) (P⁻¹ • o) (P⁻¹ • (b • o)) |q|
        (abs_nonneg q) hx ⟨hbwin.1, hbwin.2.1⟩ (by simpa only [hbM] using hquad)
      have hle := (dist_le_iff_in_frame P z o (b • o)).mp
        (hf b (subset_highTailFacets γ F hb))
      exact False.elim (not_le_of_gt hstrict hle)

end WP.Geometry.HyperbolicDirichlet
