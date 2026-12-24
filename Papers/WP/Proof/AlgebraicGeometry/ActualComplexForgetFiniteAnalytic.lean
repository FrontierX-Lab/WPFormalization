import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskArrow

/-! Finite holomorphic comparisons on a ball in the moving total space. -/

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

variable {P : Pieces Y d} (R : P.Pairs) {i j : Index Y}

theorem finite_analytic {A B : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] {I : Type} [Finite I]
    {f : I → A → B} {g : A → B} {x : A} (hf : ∀ i, AnalyticAt ℂ (f i) x)
    (hg : AnalyticAt ℂ g x) (h : ∀ᶠ t in 𝓝 x, ∃ i, f i t = g t) :
    ∃ i, f i =ᶠ[𝓝 x] g := by
  classical
  have ha : ∀ᶠ t in 𝓝 x, ∀ i, AnalyticAt ℂ (f i) t :=
    eventually_all.mpr fun i => (hf i).eventually_analyticAt
  obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp (h.and (ha.and hg.eventually_analyticAt))
  have hm : x ∈ ball x r := mem_ball_self hr
  have hf' (i : I) : AnalyticOnNhd ℂ (f i) (ball x r) := fun _ hw => (hb hw).2.1 i
  have hg' : AnalyticOnNhd ℂ g (ball x r) := fun _ hw => (hb hw).2.2
  by_contra! hn
  have avoid (t : Finset I) : ∃ y ∈ ball x r, ∀ᶠ w in 𝓝 y, ∀ i ∈ t, f i w ≠ g w := by
    induction t using Finset.induction_on with
    | empty => exact ⟨x,hm,by simp⟩
    | @insert i t _ ih =>
      obtain ⟨y,hy,hh⟩ := ih
      have hu : ∃ᶠ w in 𝓝 y, f i w ≠ g w := by
        by_contra! he
        have he' := (hf' i).eqOn_of_preconnected_of_eventuallyEq hg'
          (convex_ball x r).isPreconnected hy he
        exact hn i (he'.eventuallyEq_of_mem (ball_mem_nhds x hr))
      obtain ⟨z,hz,hz',ht⟩ := (hu.and_eventually ((isOpen_ball.eventually_mem hy).and
        hh.eventually_nhds)).exists
      refine ⟨z,hz',?_⟩
      filter_upwards [ht,(((hf' i z hz').continuousAt.sub
        (hg' z hz').continuousAt).eventually_ne (sub_ne_zero.mpr hz))] with w hw hw'
      rw [Finset.forall_mem_insert]
      exact ⟨sub_ne_zero.mp hw',hw⟩
  let _ := Fintype.ofFinite I
  obtain ⟨y,hy,hh⟩ := avoid Finset.univ
  obtain ⟨i,hi⟩ := (hb hy).1
  exact hh.self_of_nhds i (Finset.mem_univ i) hi


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
