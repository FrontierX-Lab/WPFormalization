import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyCentral

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ

open Metric

theorem no_constant_germ (ha : ∀ z, Plot a z) (hn : ∃ z, a z ≠ a 0)
    {p : Point X} {x : ℂ} (hx : ∀ᶠ w in 𝓝 x, a w = p) : False := by
  let U := {t | ∀ᶠ w in 𝓝 t, a w = p}
  have hU : IsClopen U := by
    refine ⟨isClosed_of_closure_subset ?_,isOpen_setOfPred_eventually_nhds⟩
    intro z hz
    obtain ⟨T,hT,j,hj,t,ht⟩ := through (a z)
    obtain ⟨b,hb,he⟩ := (ha z).lift _ ht
    unfold AnalyticPoints RegularNear at hb
    obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp (hb.and he)
    obtain ⟨w,hw,hp⟩ := mem_closure_iff.mp hz _ isOpen_ball (mem_ball_self hr)
    have hd : ∀ᶠ y in 𝓝 w, b y = b w := by
      filter_upwards [isOpen_ball.eventually_mem hw,show ∀ᶠ y in 𝓝 w, a y = p from hp]
        with y hy hy'
      apply (cancel_mono j).mp
      rw [(hr' hy).2,(hr' hw).2,hy',(show ∀ᶠ y in 𝓝 w, a y = p from hp).self_of_nhds]
    change ∀ᶠ y in 𝓝 z, a y = p
    filter_upwards [ball_mem_nhds z hr] with y hy
    have hh : b y = b w := by
      apply eval_injective
      refine RingHom.ext fun s => ?_
      have hs : AnalyticOnNhd ℂ (fun u => complexPointEval (b u) s) (ball z r) :=
        fun u hu => (hr' hu).1 s
      exact hs.eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_const (v := complexPointEval (b w) s))
        (convex_ball z r).isPreconnected hw
        (hd.mono fun u hu => by dsimp; rw [hu]) hy
    rw [← (hr' hy).2,hh,(hr' hw).2]
    exact (show ∀ᶠ y in 𝓝 w, a y = p from hp).self_of_nhds
  have hh : ∀ y, a y = p := fun y =>
    (show ∀ᶠ t in 𝓝 y, a t = p from (Set.eq_univ_iff_forall.mp
      (hU.eq_univ ⟨x,hx⟩)) y).self_of_nhds
  obtain ⟨y,hy⟩ := hn
  exact hy ((hh y).trans (hh 0).symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
