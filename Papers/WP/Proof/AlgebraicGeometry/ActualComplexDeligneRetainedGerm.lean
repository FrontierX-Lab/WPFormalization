import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBlendedPair

/-! Local equality and residual vanishing when two scalar cutoffs retain the reading. -/

noncomputable section
set_option autoImplicit false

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

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

open Plane

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))


theorem retained_germ {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) {g g' : Relative.Field (U)} (f : Relative.Field (U))
    {i : Fin S.size} {z : ℂ} (hz : z ∈ (K i))
    {φ η : ℝ → ℝ} {b : ℝ} (hφ : Retains φ b) (hη : Retains η b)
    {q : Model e → ℝ} (h : InFrame m (I i) q ((L i) (x, z)))
    (hb : ‖q ((L i) (x, z))‖ < b)
    (hg : g.val i =ᶠ[𝓝 (x, z)] (φ ∘ q) ∘ (L i))
    (hg' : g'.val i =ᶠ[𝓝 (x, z)] (η ∘ q) ∘ (L i)) :
    restrict x (g.val i) =ᶠ[𝓝 z] restrict x (g'.val i) ∧
    ((Display.full g A f).slice x).residual i z = 0 := by
  have ht := (S.patch i).sheet_near R hx he hY hZ hz
  refine ⟨?_,(S.residual_germ R hx he hY hZ m ha f hz hφ h hb hg).self_of_nhds.2⟩
  have heq := ((hφ _ hb.le).trans (hη _ hb.le).symm).comp_tendsto
    (h.smooth.continuousAt.tendsto.comp ht.1.continuousAt.tendsto)
  have hp : Tendsto (fun w => (x,w)) (𝓝 z) (𝓝 (x,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
  exact ((hg.trans heq).trans hg'.symm).comp_tendsto hp

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
