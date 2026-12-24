import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkPath
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkRealization

/-! Retain the common comparison chart at every nearby point of the moving graph. -/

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


namespace Patch

variable {j : Index Y} {x : Model d}
    (D : Patch F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation:max "pt " B:max => Spec (CommRingCat.of B)
variable {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "t" => lifted D R hx p s hs

local notation "C₀" => Pieces.curve P j x
local notation "G" => cartesianStableFamily (StableMarkedFamilyOver.family (P.family j)) p

open Deligne.MarkTest


local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B₁" => pullback.fst L M
local notation "V₁" => pullback.snd L M

open Vertical Position
local notation "E₁" => ComparisonChart.span (Landing.chart (F D.i))
local notation "E₂" => Pair.span A
local notation "σ" => pullback.snd pr p
local notation "ρ" => pullback.fst pr p


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]


open WP.Geometry.ModuleHomSheaf.UnitPullback
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [Smooth (P.curve j x).prestable.projection] [IsOpenImmersion p]

variable (U : (pullback (P.family j).family.prestable.projection p).affineOpens)
    (c : Γ(pullback (P.family j).family.prestable.projection p, U.val))
    (hc : (actualStableMarkingDivisorIdeal
      (cartesianStableFamily (P.family j).family p)).ideal U = Ideal.span {c})

local notation "f₀" => Patch.markValue D R hx p s hs U c

variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

def Along (m : (K₁).over U.val ≅ SheafOfModules.unit ((G).prestable.curve.ringCatSheaf.over U.val))
    (z : ℂ) (u : Model e → ℂ) : Prop :=
  letI := reduced_piece Q D.i
  ∃ (N : Type) (_ : CommRing N) (r : pt N ⟶ pullback L M)
    (l : pt N ⟶ U.val.toScheme) (b : Model e → Point (pt N)),
    let a := l ≫ U.val.ι
    let y := (r ≫ B₁) ≫ L₁
    let q := pullback.snd σ (a ≫ σ)
    let w := graphPoint G a
    ∃ (f : pullback σ (a ≫ σ) ⟶ (removed hr Q₁).family.prestable.curve)
      (he : w ≫ f = y ≫ mark hr Q₁)
      (_ : IsPullback f q (removed hr Q₁).family.prestable.projection y)
      (hI : IsIso (conormalMap (mark hr Q₁) w f y he)),
      letI := hI
      let I := asIso (conormalMap (mark hr Q₁) w f y he) ≪≫ diagonalAdjunction G a
      let E := onGraph p U m l
      D.Follows R p r q (pullback.fst σ (a ≫ σ)) f ∧
      r ≫ D.place R = a ≫ ρ ∧ AnalyticPoints b (D.a z) ∧
      ∀ᶠ v in 𝓝 (D.a z), b v ≫ r = D.route R hx v ∧
        b v ≫ (r ≫ B₁) = (F D.i).point v ∧ b v ≫ a = (t) v ∧
        complexPointEval (b v) (LocalRead.scalar (hr := hr) D.i y a I E) = (f₀) v * u v

omit [Smooth (P.curve j x).prestable.projection] [IsOpenImmersion p] in
theorem Along.realized {m : (K₁).over U.val ≅
    SheafOfModules.unit ((G).prestable.curve.ringCatSheaf.over U.val)}
    {z : ℂ} {u : Model e → ℂ} (h : D.Along R hx p s hs U c m z u) :
    D.Realized R hx p s hs U c m z u := by
  let _ := reduced_piece Q D.i
  obtain ⟨N,hN,r,l,b,f,he,hq,hI,_,hp,hb,hv⟩ := h
  exact ⟨N,hN,r,l,b,f,he,hq,hI,hp,hb,hv.mono fun _ hy => hy.2⟩

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
