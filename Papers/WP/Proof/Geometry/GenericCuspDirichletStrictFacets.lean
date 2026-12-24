import Papers.WP.Proof.Geometry.HighTailStrictDistance
import Papers.WP.Proof.Geometry.GenericCuspDirichletHeightGap
import Papers.WP.Proof.Geometry.ParabolicNeighbourStrip

noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps

namespace WP.Geometry.HyperbolicDirichlet

/-- Actual high facets have strict slack at every excluded group label. The finite
window retains all tied top labels, including duplicates of the same physical site.
If the center is below the attained maximum, its sufficiently high cell is empty. -/
theorem exists_dirichlet_high_tail_strict_facets_at_depth
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o : ℍ) (e : ℝ) (he : 0 < e)
    (ho : OrbitSurface.projection Γ o ∈ deepParabolicTruncation Γ e)
    (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ) (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q) :
    ∃ Y : ℝ, |q| / (2 * Real.sinh e) < Y ∧ ∃ F : Finset Γ,
      (↑F : Set Γ) = highWindowSites Γ P q o ∧
        ∀ z : ℍ, Y < (P⁻¹ • z).im →
          (z ∈ dirichletCell Γ o ↔
            ∀ a ∈ highTailFacets γ F, dist z o ≤ dist z (a • o)) ∧
          (z ∈ dirichletCell Γ o →
            ∀ a : Γ, a ∉ highTailFacets γ F → dist z o < dist z (a • o)) := by
  classical
  obtain ⟨F, hF, _, M, b, hb, hbM, hyoM, δ, hδ, _, hall⟩ :=
    exists_high_window_gap_at_depth Γ o e he ho γ hγ P q hq hform
  let cut := |q| / (2 * Real.sinh e)
  by_cases hM : M = (P⁻¹ • o).im
  · rw [hM] at hbM hyoM hall
    let A := (P⁻¹ • o).im * ((|q| / 2) ^ 2 + (P⁻¹ • o).im ^ 2)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    let Y := max cut (1 + A / δ) + 1
    have hY : cut < Y := by dsimp only [Y]; linarith [le_max_left cut (1 + A / δ)]
    have hslack (z : ℍ) (hz : Y < (P⁻¹ • z).im)
        (hx : |(P⁻¹ • z).re - (P⁻¹ • o).re| ≤ |q| / 2)
        (a : Γ) (ha : a ∉ highTailFacets γ F) : dist z o < dist z (a • o) := by
      have hquad : A < δ * (P⁻¹ • z).im ^ 2 := ratio_lt_square A δ _ hA hδ
        (by dsimp only [Y] at hz; linarith [le_max_right cut (1 + A / δ)])
      have hs : (P⁻¹ • (a • o)).im ≤ (P⁻¹ • o).im - δ ∨
          ((P⁻¹ • (a • o)).im = (P⁻¹ • o).im ∧
            |q| < |(P⁻¹ • (a • o)).re - (P⁻¹ • o).re|) := by
        by_cases heq : (P⁻¹ • (a • o)).im = (P⁻¹ • o).im
        · refine Or.inr ⟨heq, lt_of_not_ge ?_⟩
          intro hnear
          exact ha (mem_highTailFacets_of_near_high_site Γ P γ q hq hform o F hF a
            (by rw [heq]; linarith [(P⁻¹ • o).im_pos]) hnear)
        · exact Or.inl ((hall a).2 heq)
      have hstrict := dist_lt_of_high_strip_site (P⁻¹ • z) (P⁻¹ • o)
        (P⁻¹ • (a • o)) |q| δ (abs_nonneg q) hδ hx hquad hs
      simpa only [(isometry_smul ℍ P⁻¹).dist_eq] using hstrict
    refine ⟨Y, hY, F, hF, ?_⟩
    intro z hz
    constructor
    · constructor
      · exact fun h a _ => h a
      · intro hf a
        by_cases ha : a ∈ highTailFacets γ F
        · exact hf a ha
        · exact (hslack z hz
            (frame_strip_of_finite_comparisons Γ P γ q hq hform o z F hf) a ha).le
    · intro hcell
      exact hslack z hz (frame_strip_of_neighbours Γ P γ q hq hform o z
        (hcell γ) (hcell γ⁻¹))
  · have hMgt : (P⁻¹ • o).im < M := lt_of_le_of_ne hyoM (Ne.symm hM)
    let A := (P⁻¹ • o).im * ((3 * |q| / 2) ^ 2 + M ^ 2)
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    let Y := max cut (1 + A / (M - (P⁻¹ • o).im)) + 1
    have hY : cut < Y := by
      dsimp only [Y]
      linarith [le_max_left cut (1 + A / (M - (P⁻¹ • o).im))]
    have hempty (z : ℍ) (hz : Y < (P⁻¹ • z).im)
        (hf : ∀ a ∈ highTailFacets γ F, dist z o ≤ dist z (a • o)) : False := by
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
      exact not_le_of_gt hstrict hle
    refine ⟨Y, hY, F, hF, ?_⟩
    intro z hz
    constructor
    · constructor
      · exact fun h a _ => h a
      · exact fun hf => False.elim (hempty z hz hf)
    · intro hcell
      exact False.elim (hempty z hz (fun a _ => hcell a))

end WP.Geometry.HyperbolicDirichlet
