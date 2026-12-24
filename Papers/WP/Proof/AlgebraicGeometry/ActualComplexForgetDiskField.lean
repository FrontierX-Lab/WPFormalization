import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCurvature
/-! Extend a function on the marked atlas as a field over the actual moving disk cover. -/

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

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

theorem field_of_invariant (f : Index Z → Model e → ℝ)
    (hf : ∀ i z, z ∈ (K i) → ∀ᶠ p in 𝓝 (x, z), ContDiffAt ℝ ∞ (f (I i) ∘ (L i)) p)
    (hi : ∀ i j z, z ∈ ((U).change i j).coord.source →
      ∀ᶠ p in 𝓝 (x, z), Nonempty (Q.curve (I i) ((L i) p) ⟶
        Q.curve (I j) ((L j) (((U).change i j).F p))) →
        f (I i) ((L i) p) = f (I j) ((L j) (((U).change i j).F p))) :
    ∃ s : Relative.Field (U), ∀ i z, z ∈ (K i) →
      s.val i =ᶠ[𝓝 (x,z)] f (I i) ∘ (L i) := by
  have aux (i : Fin S.size) : ∃ g : Model d × ℂ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ z ∈ (K i), g =ᶠ[𝓝 (x,z)] f (I i) ∘ (L i) := by
    have hc := (isCompact_singleton (x := x)).prod (isCompact_closedBall (0 : ℂ) (S.disk i).r)
    obtain ⟨g,hg,_,heq⟩ := Relative.local_extension hc (f (I i) ∘ (L i)) (by
      rintro ⟨w,z⟩ ⟨hw,hz⟩
      change w = x at hw
      subst w
      exact hf i z hz)
    exact ⟨g,hg,fun z hz => heq _ ⟨rfl,hz⟩⟩
  choose g hg heq using aux
  refine ⟨⟨g,hg,?_⟩,heq⟩
  intro i j z hz
  have hd := (Motion.expand i j hz).1
  obtain ⟨ht,h⟩ := (S.disk i).moves (S.disk j) hd
  have hc := ((S.patch i).cross_overlap (S.patch j) R hx he hY hZ hd).1.continuousAt.tendsto
  rw [(S.patch i).cross_at (S.patch j) R hx he hY hZ
    (ball_subset_closedBall hd.1) (ball_subset_closedBall ht) h] at hc
  filter_upwards [heq i z (ball_subset_closedBall hd.1),
    hc.eventually (heq j _ (ball_subset_closedBall ht)),hi i j z hz,
    (S.patch i).agrees_near R hx he hY hZ (S.patch j) hd] with p hu hv hp ha
  exact hu.trans ((hp ha).trans hv.symm)
end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
