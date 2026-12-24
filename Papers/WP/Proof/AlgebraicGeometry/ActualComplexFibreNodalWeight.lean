import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRegularEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreFlatLog
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMovingDisks

/-! Smoothness of the logarithmic norm also at a nodal parameter, using
constant local metrics and invertible sections over the omitted part. -/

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

namespace Regular

variable {d g n u v : ℕ} {ι : Type} [Fintype ι] (R : Regular ι (Model d))

local notation "ground" => Spec (CommRingCat.of ℂ)

inductive Reads (y : Model d) {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} (p : Data X u v) : ℝ → (Fin u → ℂ) → (Fin v → ℂ) → Prop
  | of_disks {κ : Type} [Fintype κ] {K : Plane.Cover κ} {V : Type}
      [AddCommGroup V] [Module ℝ V] (T : Plane.Tests K V) (s t : V)
      {Ω : κ → ℂ → ℝ} (hΩ : ∀ j, Continuous (Ω j))
      {l j : ℕ} {D : Cut F 3 l} {E : Cut F 2 j} (h : p.Allowed D E)
      (e : ι ↪ κ) (hn : ∀ i z, 0 ≤ K.weight i i z)
      (hz : ∀ j ∉ Set.range e, ∀ z, z ∈ tsupport (K.weight j j) → FlatAt (Ω j) (T.value t j) z)
      (hw : ∀ i, K.weight (e i) (e i) = restrict y (R.wt i))
      (hf : ∀ i, T.value t (e i) = restrict y (R.first i))
      (hg : ∀ i, T.value s (e i) = restrict y (R.second i))
      (ha : ∀ i, Ω (e i) = restrict y (R.curvature i)) :
      Reads y p ((T.energy hΩ).potential h s t) (evaluate p.cubic D E) (evaluate p.quad D E)

variable {F : StableMarkedCurveFamily ground g n}
    {X : Triple F} {p : Data X u v} {y : Model d} {a : ℝ}
    {b : Fin u → ℂ} {c : Fin v → ℂ}

theorem Reads.value (h : R.Reads y p a b c) :
    let incoming := (∏ i, b i) / ∏ i, c i
    a = R.height y - Real.log (Complex.normSq incoming) ∧ incoming ≠ 0 := by
  cases h with
  | of_disks T s t hΩ h e hn hz hw hf hg ha =>
    dsimp only
    have he := R.fibre T s t hΩ y e hn
      (fun j hj z h => (hz j hj z h).zero (T.smooth t j)) hw hf hg ha
    rw [← incoming_product h, he]
    exact ⟨rfl, (Moving.incoming h).ne_zero⟩

omit [Fintype ι] in
theorem Reads.analytic {P : Fin u → Model d → ℂ} {Q : Fin v → Model d → ℂ}
    (h : R.Reads y p a (fun i => P i y) (fun i => Q i y))
    (hp : ∀ i, AnalyticAt ℂ (P i) y) (hq : ∀ i, AnalyticAt ℂ (Q i) y) :
    AnalyticAt ℂ (fun z => (∏ i, P i z) / ∏ i, Q i z) y := by
  have he : ∀ b c, R.Reads y p a b c →
      ∃ l j, ∃ (D : Cut F 3 l) (E : Cut F 2 j), p.Allowed D E ∧ c = evaluate p.quad D E := by
    intro b c h'
    cases h' with
    | of_disks _ _ _ _ hh _ _ _ _ _ _ _ => exact ⟨_, _, _, _, hh, rfl⟩
  obtain ⟨_, _, _, _, hh, hh'⟩ := he _ _ h
  exact holomorphic_incoming hp hq hh fun i => congrFun hh' i

end Regular

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
