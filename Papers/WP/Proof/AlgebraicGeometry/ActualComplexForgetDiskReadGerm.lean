import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskRead

/-! Reading a nearby position and transporting the source parameter along an actual arrow. -/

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


theorem read_germ (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C) (R : Q.Pairs)
    (D : Fibre.Patch F C) {w : ℂ} (hw : w ∈ ball 0 D.disk.r)
    (hy : D.disk.point w = (F.fixed i hz u).point) :
    ∃ (b : Model e → ℂ) (a : Arrow R), AnalyticAt ℂ b z ∧ b z = w ∧
      a.i = D.i ∧ a.j = i ∧ D.a w ∈ a.branch.change.source ∧
      ∀ᶠ y in 𝓝 z, ∀ (ht : y ∈ (Q i).coordinates.domain)
        (h : F.onChart i y = F.onChart i z), F.atPoint i ht h u = D.disk.point (b y) ∧
          a.branch.change (D.a (b y)) = y := by
  obtain ⟨f,b,hf,hf₀,hb,hb₀,hi,hp⟩ := F.disk_read hr he hY hZ i hz u D.disk
    (ball_subset_closedBall hw) hy
  have hc : ∀ᶠ t in 𝓝 w, Nonempty (Q.curve D.i (D.a t) ⟶ Q.curve i (f t)) := by
    filter_upwards [isOpen_ball.eventually_mem hw,hp] with t ht h
    have h' := ball_subset_closedBall ht
    obtain ⟨hf',ht',he'⟩ := h
    let v := eqToHom (congrArg (P.curve (F.onIndex D.i)) (D.projects t h')) ≫ D.u
    let r := eqToHom (congrArg (P.curve (F.onIndex i)) ht') ≫ u
    obtain ⟨a,_,_⟩ := (F.fixed_iff _ _ (D.lands t) hf' v r).mp
      ((D.position t h').trans he'.symm)
    exact ⟨a⟩
  obtain ⟨a,ha,hj,hs,hm⟩ := Fibre.arrow_germ R (D.analytic _ (ball_subset_closedBall hw))
    hf (D.lands w) (hf₀.symm ▸ hz) hc
  refine ⟨b,a,hb,hb₀,ha,hj,hs,?_⟩
  have ht : Tendsto b (𝓝 z) (𝓝 w) := hb₀ ▸ hb.continuousAt
  filter_upwards [hi,ht.eventually hp,ht.eventually hm] with y h h' h''
  intro hy' he'
  have hi' := h he'
  constructor
  · rw [hi'] at h'
    obtain ⟨_,_,hu⟩ := h'
    exact hu
  exact h''.trans hi'

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
