import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTransferReadings
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSpecializedPair

/-! The same normalized target determines the unadjusted scalar on a second symbol. -/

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

local notation "base" => StableMarkedFamilyOver.family (P.family j)
open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

variable {k₀ : DetFrames P} {x₀ : Model d}
    {M : Symbol.Germ B (k₀ j) (P j).coordinates x₀}
    {W : NormalWindow k₀ j}


variable {a b : ℕ} {c w : ℂ} {X₀ : Triple C}



variable {X₁ : Triple (P.curve j x)} {P₁ : Resolved X₁ a b c}

theorem WideReadings.unique {t u : ℝ}
    (ht : WideReadings R hx he hY hZ m F P₁ (Iso.refl _) t)
    (hu : WideReadings R hx he hY hZ m F P₁ (Iso.refl _) u)
    (eq : ∀ φ, CentreReading R hx he hY hZ m F P₁ (Iso.refl _) φ t →
      CentreReading R hx he hY hZ m F P₁ (Iso.refl _) φ u → t = u) : t = u := by
  obtain ⟨r,hr⟩ := ht
  obtain ⟨s,hs⟩ := hu
  obtain ⟨φ,hφ,hk,hz,hm⟩ := Relative.scalar_cutoff (max r s + 1)
  have hb : Retains φ (max r s) := fun y hy => hm y (hy.trans_lt (lt_add_one _))
  exact eq φ (hr φ hφ hk hz (hb.mono (le_max_left _ _)))
    (hs φ hφ hk hz (hb.mono (le_max_right _ _)))

theorem AdaptedWindows.nearby {V₀ : NormalWindows k₀} (hV : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P) :
    ∀ y, ∀ hy : y ∈ (V₀.patch j x hx).domain,
      ∃ h : Smooth (P.curve j y).prestable.projection,
      letI := h
      ∃ t : ℝ, WideReadings R ((V₀.patch j x hx).inside hy) he hY hZ m F
        ((V₀.patch j x hx).solution y hy) (Iso.refl _) t := by
  intro y hy
  obtain ⟨A,hA,M,hm,hp⟩ := hV j x hx
  let _ := hp inferInstance
  let _ := smooth_in_window hm (hp inferInstance) hy
  refine ⟨inferInstance,?_⟩
  obtain ⟨T,B,g,f,_,_,ht⟩ := window_reading R ((V₀.patch j x hx).inside hy)
    he hY hZ m hm hy F
  exact ⟨_,ht⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
