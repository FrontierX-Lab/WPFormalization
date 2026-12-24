import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreNodalWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMovingSmooth

/-! A mixed atlas can use full submersion presentations on the smooth
fibres and constant norms near nodes on the other fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open CategoryTheory WP.AlgebraicGeometry.MarkedCurves.Deligne

variable {d g n u v : ℕ} {x : Model d} {ι : Type} [Finite ι]
    {κ : Type} {Y : κ → Family g n} {P : Pieces Y d}
    {k : DetFrames P} {B : Charts k u v} {i : Index Y} {h : Model d → ℝ}

theorem Regular.at_point (S : Regular ι (Model d))
    {L : Fin u → Model d → ℂ} {R : Fin v → Model d → ℂ}
    (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ hy, S.Reads y (B.data i y hy)
      (h y) (fun j => L j y) (fun j => R j y)) :
    ContDiffAt ℝ ∞ h x := by
  let _ := Fintype.ofFinite ι
  obtain ⟨_, hx⟩ := he.self_of_nhds
  let c := fun z => (∏ j, L j z) / ∏ j, R j z
  have hc : AnalyticAt ℂ c x := hx.analytic S hl hr
  have hn : c x ≠ 0 := (hx.value S).2
  have hs : ContDiffAt ℝ ∞ c x := (hc.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun y => Complex.normSq (c y)) x := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hs.norm_sq ℂ
  apply (S.smooth.contDiffAt.sub
    (hq.log (Complex.normSq_pos.mpr hn).ne')).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  obtain ⟨_, ez⟩ := hz
  exact (ez.value S).1

inductive Presented (B : Charts k u v) (i : Index Y) (h : Model d → ℝ) (x : Model d) : Prop
  | full (S : Symbol h x)
  | away {I : Type} [Finite I] (S : Regular I (Model d))
      {L : Fin u → Model d → ℂ} {R : Fin v → Model d → ℂ}
      (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
      (he : ∀ᶠ y in 𝓝 x, ∃ hy, S.Reads y (B.data i y hy)
        (h y) (fun j => L j y) (fun j => R j y))

def nodal_potentials (B : Charts k u v) (h : Index Y → Model d → ℝ)
    (hs : ∀ i x, x ∈ (P i).coordinates.domain → Presented B i (h i) x)
    (hc : ∀ i j x y hx hy (a : P.curve i x ⟶ P.curve j y),
      Overlap (B.data i x hx) (B.data j y hy) (asFamilyIso a) (h i x) (h j y)) :
    Potentials B where
  value := h
  compare := hc
  smooth i y hy := by
    cases hs i y hy with
    | full S => exact S.smooth.contDiffWithinAt
    | away S hl hr he => exact (S.at_point hl hr he).contDiffWithinAt

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
