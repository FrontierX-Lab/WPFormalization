import Papers.WP.Proof.Geometry.ActualFilledNormal.PuncturedChartChord
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassWindowBuffer

/-! The detour between two physical points on a sufficiently small circle
about each added cusp point has arbitrarily small actual filled length. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Spectral.FilledCapWeight WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.UniformInjectivityPath WP.V5.Geometry.ConformalNormal

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Uniform length bound for an original punctured stock cap. The directed
detour lies entirely in old points of the same filled carrier. -/
theorem exists_group_punctured_cap_detour :
    ∃ K : ℝ, 0 < K ∧ ∀ (c : ParabolicCuspClass Γ) (ρ : ℝ), 0 < ρ → ρ < fillRadius →
      ∀ (x y : ℂ), ‖x‖ = ρ → ‖y‖ = ρ →
        ∃ γ : ℝ → FilledPoint Γ, IsC1Curve (groupActualAtlas Γ) γ ∧
          γ 0 = (centerFilledChart Γ c).symm x ∧ γ 1 = (centerFilledChart Γ c).symm y ∧
          range γ ⊆ range (oldPoint Γ) ∧
          curveLength (groupActualWeight Γ) γ ≤ ENNReal.ofReal (K*ρ) := by
  obtain ⟨m,M,hm,hM,hWeight⟩ := fixed_centerWeight_bounds
  refine ⟨4*Real.sqrt M,mul_pos (by norm_num) (Real.sqrt_pos.mpr hM),?_⟩
  intro c ρ hρ hR x y hx hy
  have hx0 : x ≠ 0 := norm_pos_iff.mp (hx.symm ▸ hρ)
  obtain ⟨u,hu,hSafe,hLen⟩ := exists_two_flat_chords_avoid_center x y hx0 (hx.trans hy.symm)
  let p := newPoint Γ c
  let e := chartAt ℂ p
  let α := e.symm ∘ flatSegment x u
  let β := e.symm ∘ flatSegment u y
  have hDom (z : ℂ) (hz : ‖z‖ ≤ ρ) : z ∈ e.target := by
    change z ∈ (centerFilledChart Γ c).target
    rw [centerFilledChart_target]
    exact hz.trans_lt hR
  have hWt (z : ℂ) (hz : ‖z‖ ≤ ρ) : groupPointCoefficient Γ p z ≤ M :=
    (hWeight z (hz.trans hR.le)).2
  have hOld (z : ℂ) (hz : ‖z‖ ≤ ρ) (hne : z ≠ 0) : e.symm z ∈ range (oldPoint Γ) := by
    change (centerFilledChart Γ c).symm z ∈ _
    rw [centerFilledChart_symm_apply Γ c z (hz.trans_lt hR)]
    exact ⟨classDiskMap Γ fillCut fillCut_pos c ⟨z,hne,hz.trans_lt hR⟩,by simp [centerChart,hne]⟩
  have hA (t : ℝ) : ‖flatSegment x u t‖ ≤ ρ := (hSafe t).2.2.1.trans_eq hx
  have hB (t : ℝ) : ‖flatSegment u y t‖ ≤ ρ := (hSafe t).2.2.2.trans_eq hx
  have hα := group_chart_curve_c1 Γ p _ (flatSegment_c1 x u) (fun t => hDom _ (hA t))
  have hβ := group_chart_curve_c1 Γ p _ (flatSegment_c1 u y) (fun t => hDom _ (hB t))
  have hJoin : α 1 = β 0 := by simp only [α,β,Function.comp_apply,flatSegment_one,flatSegment_zero]
  obtain ⟨γ,hγ,h0,h1,hRange,hL⟩ := group_exists_curve_join Γ α β hα hβ hJoin
  refine ⟨γ,hγ,?_,?_,?_ ,?_⟩
  · rw [h0,show α 0 = e.symm x by simp [α,flatSegment_zero]]
    rfl
  · rw [h1,show β 1 = e.symm y by simp [β,flatSegment_one]]
    rfl
  · intro q hq
    rcases hRange hq with ⟨t,_,rfl⟩ | ⟨t,_,rfl⟩
    · exact hOld _ (hA t) (hSafe t).1
    · exact hOld _ (hB t) (hSafe t).2.1
  · rw [hL]
    have hLa := group_flat_chart_chord_length_le Γ p x u M
      (fun t => hDom _ (hA t)) (fun t => hWt _ (hA t))
    have hLb := group_flat_chart_chord_length_le Γ p u y M
      (fun t => hDom _ (hB t)) (fun t => hWt _ (hB t))
    apply (add_le_add hLa hLb).trans
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← mul_add]
    apply ENNReal.ofReal_le_ofReal
    rw [hx] at hLen
    nlinarith [mul_le_mul_of_nonneg_left hLen (Real.sqrt_nonneg M)]

end WP.V5.Spectral.ActualFilledNormal
