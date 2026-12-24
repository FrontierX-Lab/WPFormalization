import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMovingDisks
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreSmoothSymbol

/-! Smooth local determinant weights from a varying pair of split divisors. -/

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

variable {d g n u v : ℕ} {x : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f : Field C) (A : Curvature C) (r : Field C)
    {κ : Type} {Y : κ → Family g n} {P : Pieces Y d}
    {k : DetFrames P} {B : Charts k u v} {i : Index Y} {h : Model d → ℝ}

def of_evaluations (hs : C.Separate f A r)
    {L : Fin u → Model d → ℂ} {R : Fin v → Model d → ℂ}
    (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ hy, Evaluations f A r y (B.data i y hy)
      (h y) (fun j => L j y) (fun j => R j y)) :
    Symbol h x where
  Index := ι
  finite := inferInstance
  cover := C
  first := f
  second := r
  curvature := A
  separate := hs
  incoming z := (∏ j, L j z) / ∏ j, R j z
  analytic := by
    obtain ⟨_, e⟩ := he.self_of_nhds
    exact e.analytic f A r hl hr
  nonzero := by
    obtain ⟨_, e⟩ := he.self_of_nhds
    exact ((e.slice f A r).value f A r).2
  energy := by
    filter_upwards [he] with z hz
    obtain ⟨_, e⟩ := hz
    exact ((e.slice f A r).value f A r).1

def potentials (B : Charts k u v) (h : Index Y → Model d → ℝ)
    (hs : ∀ i x, x ∈ (P i).coordinates.domain → Nonempty (Symbol (h i) x))
    (hc : ∀ i j x y hx hy (a : P.curve i x ⟶ P.curve j y),
      Overlap (B.data i x hx) (B.data j y hy) (asFamilyIso a) (h i x) (h j y)) :
    Potentials B where
  value := h
  compare := hc
  smooth i y hy := by
    obtain ⟨S⟩ := hs i y hy
    exact S.smooth.contDiffWithinAt

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
