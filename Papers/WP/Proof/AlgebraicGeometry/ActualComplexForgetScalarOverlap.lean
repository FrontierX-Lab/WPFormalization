import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDifferentialOrder

/-! The germ of the marked arrow and the change of scalar on any overlap of two patches. -/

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


open Collision (markedLine)
attribute [local instance] separated

local notation "Ω" => Deligne.Adjunction.atlas C

variable [∀ i, LocallyOfFiniteType (Z i).ground]

theorem scalar_overlap (E : Patch F C) (r s : C.prestable.curve)
    (R : Q.Pairs) (f : ℂ → ℂ) (z : ℂ)
    (hf : AnalyticAt ℂ f z) (hz : z ∈ ball (0 : ℂ) D.disk.r)
    (ht : f z ∈ ball (0 : ℂ) E.disk.r)
    (he : D.disk.point =ᶠ[𝓝 z] E.disk.point ∘ f)
    (hD : AnalyticAt ℂ (D.scalar r) z) (hE : AnalyticAt ℂ (E.scalar s) (f z))
    (hr : ⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) r).originalOpen)
    (hs : ⊤ ≤ E.disk.point (f z) ⁻¹ᵁ ((Ω) s).originalOpen) :
    ∃ a : Arrow R, a.i = D.i ∧ a.j = E.i ∧ D.a z ∈ a.branch.change.source ∧
      a.branch.change ∘ D.a =ᶠ[𝓝 z] E.a ∘ f ∧
      ∀ᶠ t in 𝓝 z, (markedLine R 0).changeFrame a ((complexify e).symm (D.a t)) *
        D.scalar r t * D.disk.ratio Ω r s t = E.scalar s (f t) := by
  have hl : ⊤ ≤ D.disk.point z ⁻¹ᵁ (((Ω) r).originalOpen ⊓ ((Ω) s).originalOpen) := by
    have hs' : ⊤ ≤ D.disk.point z ⁻¹ᵁ ((Ω) s).originalOpen := he.eq_of_nhds.symm ▸ hs
    exact fun _ hx => ⟨hr hx,hs' hx⟩
  have hc : AnalyticAt ℂ (D.disk.ratio Ω r s) z :=
    D.disk.analytic_readOn _ (ball_subset_closedBall hz) hl
  have H : ∀ᶠ t in 𝓝 z, ∃ a : Q.curve D.i (D.a t) ⟶ Q.curve E.i (E.a (f t)),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (markedCotangentTransition a 0 ((Q D.i).frames 0) ((Q E.i).frames 0)).val *
          (D.scalar r t * D.disk.ratio Ω r s t) = E.scalar s (f t) := by
    filter_upwards [he,isOpen_ball.eventually_mem hz,
      hf.continuousAt.eventually (isOpen_ball.eventually_mem ht),
      D.disk.on_open (ball_subset_closedBall hz) hl] with t h h₁ h₂ h₃
    exact D.scalar_transport E r s (ball_subset_closedBall h₁) (ball_subset_closedBall h₂)
      h h₃ _ (D.disk.readOn_eq _ h₃)
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅⟩ := arrow_germ_marked R 0
    (D.analytic z (ball_subset_closedBall hz))
    ((E.analytic (f z) (ball_subset_closedBall ht)).comp hf)
    (hD.mul hc) (hE.comp hf) (D.lands z) (E.lands (f z)) H
  refine ⟨a,h₁,h₂,h₃,h₄,?_⟩
  filter_upwards [h₅] with t h
  rw [mul_assoc]
  exact h

end Patch


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
