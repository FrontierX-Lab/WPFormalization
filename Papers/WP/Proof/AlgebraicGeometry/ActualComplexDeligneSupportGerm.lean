import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneNearbyCurvature

/-! Read the vertical curvature on every nearby support in a fixed smooth local potential. -/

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

namespace System

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))


local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ


theorem Framed.vertical {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) :
    ∃ f : Fin S.size → Model d × ℂ → ℝ, (∀ i, ContDiff ℝ ∞ (f i)) ∧
      (∀ y i, A.vertical y i = Plane.dd (restrict y (f i))) ∧
        (∀ i z, z ∈ closedBall (0 : ℂ) (S.disk i).r →
          f i =ᶠ[𝓝 (x, z)] logMetric m (S.patch i).i ∘ (L i)) := by
  obtain ⟨f,hf,hq,heq⟩ := ha
  refine ⟨f,hf,?_,hq⟩
  intro y i
  funext z
  rw [Curvature.vertical, restrict, heq]
  exact (restrict_hessian y (Hermitian.J d) (hf i) z).symm

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem support_germ {P₀ : Fin S.size → Model d × ℂ → Prop}
    (h : ∀ i z, z ∈ ball (0 : ℂ) (S.disk i).small.r →
      ∀ᶠ p in 𝓝 (x, z), P₀ i p) :
    ∀ᶠ y in 𝓝 x, ∀ i z, z ∈ tsupport (restrict y ((U).weight i i)) →
      ∀ᶠ p in 𝓝 (y, z), P₀ i p := by
  apply eventually_all.mpr
  intro i
  exact Nearby.on_support ((U).compact i)
    (fun z hz => (h i z ((S.motion R hx he hY hZ).inner i hz)).eventually_nhds)

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
