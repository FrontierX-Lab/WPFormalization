import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneClippedRatio

/-! One bound on a compact moving neighborhood gives both retention and harmonicity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

open Forget.Fibre.Division
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : E × ℂ → ℝ} {c d : E × ℂ → ℂ} {x y : E} {z : ℂ}
    {w f : ℂ → ℝ} {φ : ℝ → ℝ} {P S R B : ℝ} {q : E → ℂ}

def Clear (m : E × ℂ → ℝ) (c d : E × ℂ → ℂ) (q : E → ℂ) (y : E) (P B : ℝ) : Prop :=
  ∀ z ∈ closedBall (q y) P, AnalyticAt ℂ c (y, z) ∧ AnalyticAt ℂ d (y, z) ∧
    c (y, z) ≠ 0 ∧ d (y, z) ≠ 0 ∧ ‖raw m c d (y, z)‖ ≤ B

theorem Clear.mono {P' B' : ℝ} (he : Clear m c d q y P B) (hp : P' ≤ P) (hb : B ≤ B') :
    Clear m c d q y P' B' := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he z (closedBall_subset_closedBall hp hz)
  exact ⟨h₁,h₂,h₃,h₄,h₅.trans hb⟩

theorem clear_near (hm : Continuous m) (hq : ContinuousAt q x) (hx : q x = 0)
    (hc : AnalyticAt ℂ c (x, 0)) (hd : AnalyticAt ℂ d (x, 0))
    (hn : c (x, 0) ≠ 0) (ht : d (x, 0) ≠ 0) :
    ∃ T B : ℝ, 0 < T ∧ ∀ᶠ y in 𝓝 x, Clear m c d q y T B := by
  let B := ‖raw m c d (x, 0)‖ + 1
  have hb : ‖raw m c d (x, 0)‖ < B := lt_add_one _
  have hh := (raw_regular hm.continuousAt hc.continuousAt hd.continuousAt hn ht).norm
  have hv := hc.eventually_analyticAt.and (hd.eventually_analyticAt.and
    ((hc.continuousAt.eventually_ne hn).and ((hd.continuousAt.eventually_ne ht).and
      (hh.eventually (gt_mem_nhds hb)))))
  rw [nhds_prod_eq] at hv
  obtain ⟨U,hU,V,hV,h⟩ := eventually_prod_iff.mp hv
  obtain ⟨T,hT,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  have h₀ := hq.norm.tendsto
  rw [hx,norm_zero] at h₀
  refine ⟨T / 2,B,half_pos hT,?_⟩
  filter_upwards [hU,h₀.eventually (gt_mem_nhds (half_pos hT))] with y hy hh' z hz
  have hz' : z ∈ closedBall (0 : ℂ) T := by
    rw [mem_closedBall,dist_zero_right]
    rw [mem_closedBall,dist_eq_norm] at hz
    change ‖q y‖ < T / 2 at hh'
    linarith [norm_le_norm_sub_add z (q y)]
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h hy (hs hz')
  exact ⟨h₁,h₂,h₃,h₄,le_of_lt h₅⟩

theorem Clear.read (he : Clear m c d q y P B) (hm : Continuous m)
    (hf : Clipped w f φ (raw m c d) y) (hφ : Retains φ B)
    (hz : z ∈ closedBall (q y) P) (hw : z ∈ tsupport w) :
    ReadsUnit (Relative.restrict y m) f z := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := he z hz
  exact ⟨_,(vertical_unit ⟨h₁,h₃⟩).1.div (vertical_unit ⟨h₂,h₄⟩).1 h₄,div_ne_zero h₃ h₄,
    hf.center hm hw h₁ h₂ h₃ h₄ (hφ _ h₅)⟩

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
