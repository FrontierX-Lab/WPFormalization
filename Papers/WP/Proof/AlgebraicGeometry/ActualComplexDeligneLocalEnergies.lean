import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreNodalSmooth

/-! Smoothness of local energies by smooth-fibre disks or by supported
integrals away from nodes. All labels are local to a single window. -/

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

variable {d g n : ℕ} {x : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f : Field C) (A : Curvature C) (r : Field C)
    {κ : Type} {Y : κ → Family g n} {P : Pieces Y d}
    {k : DetFrames P} {i : Index Y} {B : Window k i} {h : Model d → ℝ}

def window_symbol (hs : C.Separate f A r)
    {L : Fin B.u → Model d → ℂ} {R : Fin B.v → Model d → ℂ}
    (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ hy, Evaluations f A r y (B.data y hy)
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

theorem Regular.on_window {I : Type} [Finite I] (S : Regular I (Model d))
    {L : Fin B.u → Model d → ℂ} {R : Fin B.v → Model d → ℂ}
    (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
    (he : ∀ᶠ y in 𝓝 x, ∃ hy, S.Reads y (B.data y hy)
      (h y) (fun j => L j y) (fun j => R j y)) :
    ContDiffAt ℝ ∞ h x := by
  let _ := Fintype.ofFinite I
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

inductive WindowPresentation (B : Window k i) (h : Model d → ℝ) (x : Model d) : Prop
  | full (S : Symbol h x)
  | away {I : Type} [Finite I] (S : Regular I (Model d))
      {L : Fin B.u → Model d → ℂ} {R : Fin B.v → Model d → ℂ}
      (hl : ∀ j, AnalyticAt ℂ (L j) x) (hr : ∀ j, AnalyticAt ℂ (R j) x)
      (he : ∀ᶠ y in 𝓝 x, ∃ hy, S.Reads y (B.data y hy)
        (h y) (fun j => L j y) (fun j => R j y))

def local_energies (W : Windows k)
    (t : ∀ i x, x ∈ (P i).coordinates.domain → Model d → ℝ)
    (hs : ∀ i x hx y, y ∈ (W.patch i x hx).domain →
      WindowPresentation (W.patch i x hx) (t i x hx) y)
    (hc : ∀ i j x y hx hy z w hz hw (a : P.curve i z ⟶ P.curve j w),
      Related ((W.patch i x hx).data z hz) ((W.patch j y hy).data w hw) a
        (t i x hx z) (t j y hy w)) :
    Localized W where
  value := t
  compare := hc
  smooth i x hx y hy := by
    cases hs i x hx y hy with
    | full S => exact S.smooth.contDiffWithinAt
    | away S hl hr he => exact (S.on_window hl hr he).contDiffWithinAt

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
