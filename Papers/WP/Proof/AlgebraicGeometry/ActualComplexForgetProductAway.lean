import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCover

/-! Extending the punctured formula across a centre outside the prescribed set. -/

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace Orders

open SignedDegree Deligne.Adjunction

attribute [local instance] separated

local notation "X" => C.prestable.curve

variable {j : C.prestable.curve}
    (B : SignedDegree.Differential (Deligne.Adjunction.atlas C) j)



open Pieces.Moving.Radial
variable [Smooth C.prestable.projection] (D : Patch F C)

local notation "Ω" => Deligne.Adjunction.atlas C
local notation "m" => System.mass (C := C) (location B) (amount B) (D.disk.point 0)

omit [Smooth C.prestable.projection] in
theorem away_zero (h : ∀ a, D.disk.point 0 ≠ location B a) :
    ⊤ ≤ D.disk.point 0 ⁻¹ᵁ ((Ω) j).originalOpen := by
  let w := D.disk.point 0 (IsLocalRing.closedPoint ℂ)
  have hw : w ∈ ((Ω) j).originalOpen := by
    by_contra hx
    obtain ⟨a,ha⟩ := B.point.surjective ⟨w,hx⟩
    exact h (.inl a) (D.disk.center_eq (B.localExpression a).toParameter
      (congrArg Subtype.val ha).symm)
  intro y _
  rw [Subsingleton.elim y (IsLocalRing.closedPoint ℂ)]
  exact hw

variable {B D} (G : Display B D)

theorem Display.away {z : ℂ} (hz : z ∈ ball 0 D.disk.r)
    (h : ∀ a, D.disk.point z ≠ location B a) :
    (⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) j).originalOpen) ∧
      D.scalar G.index z * D.disk.ratio Ω G.index j z = localSection G.u m z := by
  by_cases hn : z = 0
  · subst z
    have hs := away_zero B D h
    have hw : m = 0 := by
      by_contra hu
      obtain ⟨a,ha⟩ := System.mass_support (C := C) _ _ _ hu
      exact h a ha
    have hb : ⊤ ≤ D.disk.point 0 ⁻¹ᵁ (((Ω) G.index).originalOpen ⊓ ((Ω) j).originalOpen) :=
      le_inf (G.inside 0 hz) hs
    have ha : ContinuousAt (D.disk.ratio Ω G.index j) 0 :=
      (D.disk.analytic_readOn _ (ball_subset_closedBall hz) hb).continuousAt
    refine ⟨hs,?_⟩
    have H := ((G.analytic 0 hz).continuousAt.mul ha).continuousWithinAt
      (s := ({0} : Set ℂ)ᶜ)
    have he : (fun y => D.scalar G.index y * D.disk.ratio Ω G.index j y) =ᶠ[𝓝[≠] 0] G.u := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
        self_mem_nhdsWithin] with y hy hn
      exact (G.off y hy hn).2.trans (by rw [localSection,hw,zpow_zero,one_mul])
    rw [localSection,hw,zpow_zero,one_mul]
    exact tendsto_nhds_unique (H.congr' he)
      (G.smooth.continuous.continuousAt.continuousWithinAt)
  exact G.off z hz hn

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
