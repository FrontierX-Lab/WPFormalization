import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckChart

/-! Transverse disks of degree one for the analytic smoothing parameters. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n d : ℕ} {ι : Type} (Y : ι → StableMarkedFamilyOver k g n) (i : ι)
  [IsAffine (Y i).base] (A : LocalChart (Y i).ground d) {x : Model d}
local notation "F" => StableMarkedFamilyOver.family (Y i)
local notation "p" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Y i)))


open StableReal.Joint.Surface.Sphere.Monodromy

theorem modeled_meridian [LocallyOfFiniteType (Y i).ground] (hx : x ∈ A.domain)
    (hc : ∀ L : StableMarkedCurveFamily D g n, AtlasAt Y Jet.base L) :
    let I := Nodes F (A.point x)
    ∃ (M : ∀ j : I, Sheet.ModelAt F (j.val ≫ SmoothingDensity.inc F)),
      let t := fun j y => (M j).pair.parameter (A.point y)
      ∀ V ∈ 𝓝 x, ∀ᶠ y in 𝓝 x, Smooth (pullback.snd p (A.point y)) →
        ∀ j, ∃ γ : ℂ → Model d, γ 1 = y ∧
          (∀ a, ‖a‖ ≤ 1 → AnalyticAt ℂ γ a ∧ γ a ∈ V ∩ A.domain ∧
            (Smooth (pullback.snd p (A.point (γ a))) ↔ a ≠ 0) ∧
            t j (γ a) = a * t j y ∧ ∀ l, l ≠ j → t l (γ a) = t l y) ∧
          ∃ (h : Continuous fun a : Circle => t j (γ a)) (h' : ∀ a : Circle, t j (γ a) ≠ 0),
            turn (fun a : Circle => t j (γ a)) h h' = 1 := by
  classical
  obtain ⟨e,c,M,hx',h₀,ha,hi,h⟩ := modeled_chart Y i A hx hc
  refine ⟨M,?_⟩
  dsimp only
  intro V hV
  have hi' : Tendsto c.symm (𝓝 0) (𝓝 x) := by
    have h₂ : c.symm 0 = x := h₀ ▸ c.left_inv hx'
    exact hi.continuousAt.tendsto.trans (tendsto_id.mono_right (by rw [h₂]))
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp
    (h.and (hi.eventually_analyticAt.and (hi'.eventually (eventually_mem_set.mpr hV))))
  have hb : ∀ᶠ y in 𝓝 x, c y ∈ Metric.ball 0 r := by
    apply ha.continuousAt.eventually
    exact Metric.isOpen_ball.eventually_mem (by simp [h₀,hr])
  filter_upwards [c.open_source.eventually_mem hx',hb] with y hy hy'
  obtain ⟨⟨-,-,hU₀,hE₀⟩,-,-⟩ := hr' hy'
  rw [c.left_inv hy] at hU₀ hE₀
  intro hs j
  let z := c y
  have hn : ∀ l, z (e l) ≠ 0 := hU₀.mp hs
  let b := fun a : ℂ => Function.update z (e j) (a * z (e j))
  have hb' (a) : AnalyticAt ℂ b a := by
    refine analyticAt_pi_iff.mpr fun l => ?_
    by_cases hl : l = e j
    · subst l
      simp only [Function.update_self]
      exact analyticAt_id.mul analyticAt_const
    simp only [Function.update_of_ne hl]
    exact analyticAt_const
  have hba (a : ℂ) (ha' : ‖a‖ ≤ 1) : b a ∈ Metric.ball 0 r := by
    rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
    rw [Metric.mem_ball,dist_zero_right] at hy'
    intro l
    by_cases hl : l = e j
    · subst l
      rw [show b a (e j) = a * z (e j) by simp [b],norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha').trans_lt
        ((norm_le_pi_norm z _).trans_lt hy')
    rw [show b a l = z l from Function.update_of_ne hl _ _]
    exact (norm_le_pi_norm z _).trans_lt hy'
  have ht (a : ℂ) (ha' : ‖a‖ ≤ 1) :
      (M j).pair.parameter (A.point (c.symm (b a))) = a * z (e j) := by
    rw [(hr' (hba a ha')).1.2.2.2 j]
    simp [b]
  refine ⟨c.symm ∘ b,by simp [b,z,c.left_inv hy],?_,?_⟩
  · intro a ha'
    obtain ⟨⟨-,hA,hU,hE⟩,hd,hW⟩ := hr' (hba a ha')
    refine ⟨hd.comp (hb' a),⟨hW,hA⟩,hU.trans ?_,?_,?_⟩
    · constructor
      · intro h₂ ha₀
        apply h₂ j
        simp [b,ha₀]
      intro ha₀ l
      by_cases hl : l = j
      · subst l
        simpa [b] using mul_ne_zero ha₀ (hn j)
      simpa only [b,Function.update_of_ne (e.injective.ne hl)] using hn l
    · rw [hE₀ j]
      exact ht a ha'
    intro l hl
    rw [Function.comp_apply,hE,hE₀]
    exact Function.update_of_ne (e.injective.ne hl) _ _
  have ht' : (fun a : Circle => (M j).pair.parameter (A.point ((c.symm ∘ b) a))) =
      (fun a : Circle => (a : ℂ) * z (e j)) := funext fun a => ht _ a.norm_coe.le
  have unit_turn (f : Circle → ℂ) (hf : f = fun a : Circle => (a : ℂ) * z (e j)) :
      ∃ (h : Continuous f) (h' : ∀ a : Circle, f a ≠ 0), turn f h h' = 1 := by
    subst f
    exact ⟨continuous_subtype_val.mul continuous_const,
      fun a => mul_ne_zero a.coe_ne_zero (hn j),
      (turn_scale continuous_subtype_val (fun a : Circle => a.coe_ne_zero)
        (hn j)).trans turn_id⟩
  exact unit_turn _ ht'

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
