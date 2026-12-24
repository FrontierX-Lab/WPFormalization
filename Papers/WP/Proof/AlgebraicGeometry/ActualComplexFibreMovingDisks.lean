import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneIncomingValues
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeFromSlices

/-! Moving finite divisors with holomorphic evaluation functions. No
smoothness or holomorphicity of the product or of the energy is assumed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open _root_.AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {d g n u v : ℕ} {x : Model d} {ι : Type} [Fintype ι]
    {C : Cover ι (Hermitian.J d) x} (f : Field C) (A : Curvature C) (r : Field C)

local notation "ground" => Spec (CommRingCat.of ℂ)

inductive Evaluations (y : Model d) {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} (p : Data X u v) : ℝ → (Fin u → ℂ) → (Fin v → ℂ) → Prop
  | of_disks {K : Plane.Cover ι} {V : Type} [AddCommGroup V] [Module ℝ V]
      (T : Plane.Tests K V) (s t : V) {l j : ℕ} {D : Cut F 3 l} {E : Cut F 2 j}
      (h : p.Allowed D E)
      (hw : ∀ i, K.weight i i = restrict y (C.weight i i))
      (hn : ∀ i z, 0 ≤ K.weight i i z)
      (hf : ∀ i, T.value t i = restrict y (f.val i))
      (hg : ∀ i, T.value s i = restrict y (r.val i)) :
      Evaluations y p ((T.energy (A.continuous y)).potential h s t)
        (evaluate p.cubic D E) (evaluate p.quad D E)

variable {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} {p : Data X u v} {y : Model d} {a : ℝ}
    {b : Fin u → ℂ} {c : Fin v → ℂ}

theorem Evaluations.slice (h : Evaluations f A r y p a b c) :
    OnSlice f A r y p a ((∏ i, b i) / ∏ i, c i) := by
  cases h with
  | of_disks T s t h hw hn hf hg =>
    rw [← incoming_product h]
    exact .of_disks T s t h hw hn hf hg

theorem Evaluations.analytic {P : Fin u → Model d → ℂ} {Q : Fin v → Model d → ℂ}
    (h : Evaluations f A r y p a (fun i => P i y) (fun i => Q i y))
    (hp : ∀ i, AnalyticAt ℂ (P i) y) (hq : ∀ i, AnalyticAt ℂ (Q i) y) :
    AnalyticAt ℂ (fun z => (∏ i, P i z) / ∏ i, Q i z) y := by
  have he : ∀ b c, Evaluations f A r y p a b c →
      ∃ l j, ∃ (D : Cut F 3 l) (E : Cut F 2 j), p.Allowed D E ∧ c = evaluate p.quad D E := by
    intro b c h'
    cases h' with
    | of_disks _ _ _ hh _ _ _ _ => exact ⟨_, _, _, _, hh, rfl⟩
  obtain ⟨_, _, _, _, hh, hh'⟩ := he _ _ h
  exact holomorphic_incoming hp hq hh fun i => congrFun hh' i

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
