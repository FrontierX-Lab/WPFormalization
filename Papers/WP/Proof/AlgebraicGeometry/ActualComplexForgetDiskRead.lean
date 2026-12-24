import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskParametrization

/-! Analytic parametrization by the actual position of the extra mark on the old curve. -/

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

namespace Projection

open Fibre Metric

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)


theorem disk_read (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (D : Disk C.prestable.projection) {w : ℂ} (hw : w ∈ closedBall 0 D.r)
    (hy : D.point w = (F.fixed i hz u).point) :
    ∃ (a : ℂ → Model e) (b : Model e → ℂ), AnalyticAt ℂ a w ∧ a w = z ∧
      AnalyticAt ℂ b z ∧ b z = w ∧
      (∀ᶠ y in 𝓝 z, F.onChart i y = F.onChart i z → a (b y) = y) ∧
      ∀ᶠ t in 𝓝 w, ∃ (ht : a t ∈ (Q i).coordinates.domain)
        (h : F.onChart i (a t) = F.onChart i z), F.atPoint i ht h u = D.point t := by
  obtain ⟨p,r,hp,hp₀,hr',hr₀,_,hi,ht⟩ :=
    F.position_patch hr he hY hZ i hz u D.j D.A (D.inside w hw) hy
  let f : ℂ → ℂ := fun t => D.c + t
  have hf : AnalyticAt ℂ f w := analyticAt_const.add analyticAt_id
  refine ⟨p ∘ f,fun y => r y - D.c,hp.comp hf,hp₀,hr'.sub analyticAt_const,?_,?_,?_⟩
  · change r z - D.c = w
    rw [hr₀,add_sub_cancel_left]
  · filter_upwards [hi] with y h he
    simpa [f] using h he
  filter_upwards [hf.continuousAt.eventually ht] with t h
  exact h.2

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
