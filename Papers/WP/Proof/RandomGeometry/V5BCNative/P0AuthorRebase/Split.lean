import Papers.WP.Proof.RandomGeometry.V5BCNative.P0AuthorRebase.Domains

/-! Disintegrating each actual angular cell before adjoining child data. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Brownian.BC.P0AuthorRebase
open Common VertexRoot SourceTail P0RootProposal OrdinaryOffspring
open WP.V5.Brownian.BC.Geometry MeasureTheory Set Function
open scoped ENNReal

open CyclicReroot CoefficientRoot

theorem split_integral {red : Bool} {θ : ℝ} (hθ : θ ∈ Ico 0 (cap red)) (l r : Shape)
    (F : Coordinates (.node () l r) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F x ∂chamber red θ (.node () l r)) =
      ∫⁻ z in sector θ (cap red), ∫⁻ x, ∫⁻ y,
        F ((WP.V5.BC.splitBranch l r).symm (z,x,y)) ∂chamber red z.2 r ∂chamber red z.1 l := by
  classical
  let s := domain red θ (.node () l r)
  let e := (WP.V5.BC.splitBranch l r).symm
  let G := s.indicator F
  have hg : Measurable G := hF.indicator (measurable_domain _ _ _)
  have mp : MeasurePreserving e
      ((volume : Measure Angle).prod ((angleVolume l).prod (angleVolume r)))
      (angleVolume (.node () l r)) := (WP.V5.BC.measurePreserving_splitBranch l r).symm
  have : SigmaFinite (angleVolume l) := by unfold angleVolume; infer_instance
  have : SigmaFinite (angleVolume r) := by unfold angleVolume; infer_instance
  unfold chamber
  rw [← lintegral_indicator (measurable_domain red θ _),
    ← mp.lintegral_comp hg, lintegral_prod (fun a => G (e a)) (hg.comp e.measurable).aemeasurable,
    ← lintegral_indicator (sector_open θ (cap red)).measurableSet]
  refine lintegral_congr fun z => ?_
  have hz (x : Coordinates l) (y : Coordinates r) :
      e (z,x,y) ∈ s ↔ z ∈ sector θ (cap red) ∧
        x ∈ domain red z.1 l ∧ y ∈ domain red z.2 r := by
    rw [show s = _ from (rfl : s = domain red θ (.node () l r)), branch_mem hθ]
    have he := split_join l r z x y
    have he' : (firstAngles l r (e (z,x,y)), leftCoordinates l r (e (z,x,y)),
        rightCoordinates l r (e (z,x,y))) = (z,x,y) := he
    simp only [Prod.mk.injEq] at he'
    rw [he'.1,he'.2.1,he'.2.2]
  by_cases h : z ∈ sector θ (cap red)
  · rw [indicator_of_mem h]
    let g := fun p : Coordinates l × Coordinates r => F (e (z,p))
    have hm : Measurable g :=
      hF.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
    rw [← lintegral_prod g hm.aemeasurable, Measure.prod_restrict,
      ← lintegral_indicator ((measurable_domain red z.1 l).prod (measurable_domain red z.2 r))]
    refine lintegral_congr fun ⟨x,y⟩ => ?_
    simp only [G, g, indicator, hz, h, true_and, mem_prod]
  · rw [indicator_of_notMem h]
    rw [← lintegral_zero (μ := (angleVolume l).prod (angleVolume r))]
    exact lintegral_congr fun ⟨x,y⟩ =>
      indicator_of_notMem (fun he => h ((hz x y).mp he).1) F

end WP.V5.Brownian.BC.P0AuthorRebase
