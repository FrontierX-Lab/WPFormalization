import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatWindow

/-! Read the canonical norm after cutting away the flat regions outside the divisor disks. -/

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

open MeasureTheory

theorem omit_flat {V₀ : NormalWindows k₀} (h : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P)
    (T : System F (C₀)) (ht : T.Isolates (windowSites (V₀.contains j x hx))) :
    let U₀ := V₀.patch j x hx
    ∃ (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∀ ρ : Fin T.size → ℂ → ℝ,
        (∀ i z, T.weight i i z ≠ 0 → ρ i z ≠ 1 →
          (T.disk i).point 0 ∉ windowSites (V₀.contains j x hx) ∧
          F.FibreFlat m (T.patch i).i ((T.patch i).a z)) →
        smoothNorm R hx he hY hZ m F h.geometric =
          Real.exp (∑ i, ∫ z, (ρ i z * T.weight i i z) *
            ((Display.full g A f).slice x).value i z) / Complex.normSq (U₀.coeff x) := by
  intro U₀
  obtain ⟨B,hB,M,hM,hp⟩ := h j x hx
  let _ := hp inferInstance
  obtain ⟨A,g,f,hA,hsep,hz,hg⟩ := flat_window R hx he hY hZ m hM (V₀.contains j x hx) F T ht
  refine ⟨A,g,f,hA,hsep,?_⟩
  intro ρ hρ
  have heq := hg.self_of_nhds (V₀.contains j x hx)
  rw [smoothNorm_eq R hx he hY hZ m F h.geometric
    (hM.geometric x (V₀.contains j x hx)),heq,Display.read]
  congr 2
  unfold Slice.height Density.Partition.integral
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards with z
  have hw : ((Display.full g A f).slice x).cover.wt i z = T.weight i i z :=
    T.family_weight R hx he hY hZ i i z
  rw [hw]
  by_cases h₀ : T.weight i i z = 0
  · rw [h₀,mul_zero]
  by_cases h₁ : ρ i z = 1
  · rw [h₁,one_mul]
  obtain ⟨ha,hb⟩ := hρ i z h₀ h₁
  rw [hz i ha z (subset_tsupport _ h₀) hb,mul_zero,mul_zero]

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
