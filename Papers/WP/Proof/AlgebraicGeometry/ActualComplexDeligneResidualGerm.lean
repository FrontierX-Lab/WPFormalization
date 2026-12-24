import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskSupportSlice
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePrescribedWindow

/-! A bounded branch of the logarithm has zero residual on nearby fibres. -/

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
    {l : Fin (n + 1)} {V : Q.Pairs} (m : Hermitian.Metric (line V l))

open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density

local notation "U" => familyCover S R hx he hY hZ
local notation "L" i => Patch.sheet (S.patch i) R hx he hY hZ
local notation "H" i => Patch.familyPoint (S.patch i) R hx he hY hZ

open Plane

local notation "I" i => Patch.i (S.patch i)
local notation "K" i => closedBall (0 : ℂ) (Disk.r (S.disk i))

theorem residual_germ {A : Relative.Curvature (U)}
    (ha : S.Framed R hx he hY hZ m A) {g : Relative.Field (U)} (f : Relative.Field (U))
    {i : Fin S.size} {z : ℂ} (hz : z ∈ (K i))
    {φ : ℝ → ℝ} {b : ℝ} (hφ : Retains φ b)
    {q : Model e → ℝ} (h : InFrame m (I i) q ((L i) (x, z)))
    (hb : ‖q ((L i) (x, z))‖ < b)
    (hg : g.val i =ᶠ[𝓝 (x, z)] (φ ∘ q) ∘ (L i)) :
    ∀ᶠ p in 𝓝 (x,z), (∀ᶠ w in 𝓝 p.2, ‖q ((L i) (p.1, w))‖ < b) ∧
      ((Display.full g A f).slice p.1).residual i p.2 = 0 := by
  obtain ⟨u,hu,heq,hh⟩ := ha
  have ht := ((S.patch i).sheet_near R hx he hY hZ hz).1
  have hd : ∀ᶠ a in 𝓝 (x,z), ‖q ((L i) a)‖ < b :=
    (h.smooth.continuousAt.comp ht.continuousAt).norm.eventually (gt_mem_nhds hb)
  filter_upwards [ht.eventually_analyticAt,ht.continuousAt.eventually h.near,
    hd.eventually_nhds,hg.eventuallyEq_nhds,(heq i z hz).eventuallyEq_nhds]
    with p hp h₁ h₂ h₃ h₄
  have hr : Tendsto (fun w : ℂ => (p.1,w)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨hr.eventually h₂,?_⟩
  change coefficients (A.form i) (ver _ 1) (ver _ Complex.I) (p.1,p.2) -
    hessian Radial.J (restrict p.1 (g.val i)) 1 Complex.I p.2 = 0
  rw [sub_eq_zero,restrict_hessian p.1 (Hermitian.J d) (g.smooth i),hh]
  refine (read_as_hessian m hp h₁.1 (hu i).contDiffAt h₄ _ _).trans ?_
  exact ((h₁.chosen (hφ _ h₂.self_of_nhds.le)).pull hp rfl (g.smooth i).contDiffAt h₃ _ _).symm

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
