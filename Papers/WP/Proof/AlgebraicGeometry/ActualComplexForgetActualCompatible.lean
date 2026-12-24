import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAssembleDivisor
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetScalarOverlap

/-! The actual signed expressions meet the divisor gluing condition. -/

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

open Collision (markedLine)
variable (S : System F C) (R : Q.Pairs) (G : ∀ a, Display B (S.patch a))
local notation "L" => markedLine R 0
local notation "P₀" => S.charts R
variable [∀ i, LocallyOfFiniteType (Z i).ground]


theorem actual_compatible : compatible B S R G := by
  intro a b z _ hz
  obtain ⟨h₁,h₂,_⟩ := S.changes a b hz
  let f := S.cover.change a b
  have hf : AnalyticAt ℂ f z := (S.disk a).small.transfer_analytic (S.disk b).small hz
  have he : (S.disk a).point =ᶠ[𝓝 z] (S.disk b).point ∘ f := by
    filter_upwards [f.open_source.eventually_mem hz] with w hw
    exact (S.changes a b hw).2.2
  obtain ⟨u,hu,hv,hw,hg,hk⟩ := (S.patch a).scalar_overlap (S.patch b)
    (G a).index (G b).index R f z hf h₁ h₂ he ((G a).analytic _ h₁)
    ((G b).analytic _ h₂) ((G a).inside _ h₁) ((G b).inside _ h₂)
  refine ⟨u,hu,hv,?_,?_,hk⟩
  · change complexify e ((complexify e).symm ((S.patch a).a z)) ∈ u.branch.change.source
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact hw
  filter_upwards [hg] with t ht
  change (complexify e).symm (u.branch.change (complexify e
    ((complexify e).symm ((S.patch a).a t)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact congrArg (complexify e).symm ht

end Orders

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
