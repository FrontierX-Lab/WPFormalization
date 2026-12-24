import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDetection

/-! A regular scalar of the contraction derivative vanishes simply at every collision. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Patch

open Vertical Deligne.Adjunction Metric
local notation:max "aff " R:max => Spec (CommRingCat.of R)

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}
    [Smooth C.prestable.projection] (D : Patch F C)

def Numerator (x : Model e) (f : Model e → ℂ) : Prop :=
  letI := reduced_piece Q D.i
  ∃ (U : Scheme.{0}) (_ : IsAffine U)
    (b : Model e → Point U) (r : U ⟶ (F D.i).chart.W) (c : Γ(U, ⊤)),
    AnalyticPoints b x ∧
    (∀ᶠ z in 𝓝 x, b z ≫ r = (F D.i).point z) ∧
    (∀ᶠ z in 𝓝 x, complexPointEval (b z) c = f z) ∧
    ∀ (a : Jet.D ⟶ U), a.appTop c = 0 →
      critical (drop hr (Q.family D.i)) ((a ≫ r) ≫ (F D.i).chart.span.left)

omit [Smooth C.prestable.projection] in
theorem numerator_analytic {x : Model e} {f : Model e → ℂ} (h : D.Numerator x f) :
    AnalyticAt ℂ f x := by
  obtain ⟨_, _, _, _, c, hb, _, he, _⟩ := h
  exact (hb.self_of_nhds c).congr he

theorem numerator_transverse (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Fin n) (hi : D.disk.point 0 = C.prestable.marks i)
    {f : Model e → ℂ} (h : D.Numerator (D.a 0) f) (hz : f (D.a 0) = 0) :
    fderiv ℂ f (D.a 0) ≠ 0 := by
  let _ := reduced_piece Q D.i
  obtain ⟨U, hU, b, r, c, hb, hr, hf, hc⟩ := h
  obtain ⟨v, hv⟩ := D.detects he hY hZ i hi
  have hn : (Jet.point hb v).appTop c ≠ 0 := by
    intro h'
    have ht := hc _ h'
    rw [Jet.point_comp hb ((F D.i).regular _ (D.lands 0)) r hr v] at ht
    exact hv ht
  intro h'
  apply Jet.read_ne _ _ hn
  rw [Jet.point_value]
  refine TrivSqZeroExt.ext (hf.self_of_nhds.trans hz) ?_
  change fderiv ℂ (fun y => complexPointEval (b y) c) (D.a 0) v = 0
  have ht : (fun y => complexPointEval (b y) c) =ᶠ[𝓝 (D.a 0)] f := hf
  rw [ht.fderiv_eq (𝕜 := ℂ), h', _root_.zero_apply]

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
