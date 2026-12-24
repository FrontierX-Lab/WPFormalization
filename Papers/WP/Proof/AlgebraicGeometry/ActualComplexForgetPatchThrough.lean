import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibrePatch

/-! Retain the prescribed atlas index, anchor and central lifted point in the choice of a disk. -/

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

open Metric

namespace Patch

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (C : StableMarkedCurveFamily k g n)
    [Smooth C.prestable.projection]

theorem through (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C) :
    ∃ D : Patch F C, D.disk.point 0 = (F.fixed i hz u).point ∧ D.i = i ∧
      D.x = F.onChart i z ∧ HEq D.u u ∧ D.a 0 = z := by
  let x : Rational C.prestable.projection := ⟨(F.fixed i hz u).point,(F.fixed i hz u).section_eq⟩
  obtain ⟨U,hU,l,hl,A,w,hw,hw'⟩ := Position.coordinate C x.val x.property
  obtain ⟨a,b,r,hr',hs,ha,hb,hb₀,hm,h₁,h₂⟩ := F.position_closed_disk hr he hY hZ
    i hz u l A hw hw'
  let c := w 0
  let p := fun t => a (c + t)
  let q := fun y => b y - c
  let G := fun t => F.onChart i t = F.onChart i z → a (b t) = t
  have hp : p 0 = z := by unfold p; rw [add_zero,ha]
  have ht : ContDiff ℝ ∞ p := hs.comp (contDiff_const.add contDiff_id)
  have ih (t : ℂ) (h : t ∈ closedBall (0 : ℂ) r) : c + t ∈ closedBall c r := by
    simpa [Metric.mem_closedBall] using h
  let D : Disk C.prestable.projection :=
    ⟨U,hU,l,hl,A,c,r,hr',fun t h => (h₂ (c + t) (ih t h)).2.2.1⟩
  have h₀ : D.point 0 = x.val := by
    have hv : (fun _ : Fin 1 => c + 0) = w := by
      funext j
      rw [add_zero,Subsingleton.elim j 0]
    exact (congrArg (fun y => A.point y ≫ l) hv).trans hw'
  have hg : ∀ᶠ t in 𝓝 0, AnalyticAt ℂ b (p t) ∧ (∀ᶠ y in 𝓝 (p t), G y) := by
    have he' : Tendsto p (𝓝 0) (𝓝 z) := hp ▸ ht.continuous.continuousAt
    exact he'.eventually (hb.eventually_analyticAt.and (eventually_eventually_nhds.mpr h₁))
  obtain ⟨R,hR,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((show ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ closedBall 0 r from closedBall_mem_nhds _ hr').and
      ((shrink C D.pos D.inj).and hg))
  have H' (t : ℂ) (h : t ∈ closedBall (0 : ℂ) R) := h₂ (c + t) (ih t (H h).1)
  let B : Disk C.prestable.projection := { D with
    r := R, pos := hR, inside := fun t h => D.inside t (H h).1 }
  refine ⟨{
    disk := B, i, x := F.onChart i z, u, a := p, b := q, smooth := ht
    lands := fun t => hm _
    analytic := fun t h => (H' t h).1.comp (analyticAt_const.add analyticAt_id)
    inverse := fun t h => by
      change b (a (c + t)) - c = t
      rw [(H' t h).2.1,add_sub_cancel_left]
    projects := fun t h => (H' t h).2.2.2.choose_spec.choose
    position := fun t h => (H' t h).2.2.2.choose_spec.choose_spec
    isolated := fun t h => (H h).2.1
    read := fun t h => (H h).2.2.1.sub analyticAt_const
    covers := fun t h => by
      filter_upwards [(H h).2.2.2] with y hy he'
      change a (c + (b y - c)) = y
      rw [add_sub_cancel]
      exact hy he'
  },h₀,rfl,rfl,HEq.rfl,hp⟩

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
