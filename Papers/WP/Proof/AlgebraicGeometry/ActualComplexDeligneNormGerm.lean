import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowGerm

/-! Local smooth representatives for the determinant norm on all smooth fibres. -/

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


theorem norm_germ {V₀ : NormalWindows k₀} (h : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P) :
    ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
        (_ : Smooth (P.curve j y).prestable.projection),
        smoothNorm R hy he hY hZ m F h.geometric =
          Real.exp ((Display.full g A f).potential y) /
            Complex.normSq ((V₀.patch j x hx).coeff y) := by
  obtain ⟨B,hB,M,hM,hp⟩ := h j x hx
  let _ := hp inferInstance
  obtain ⟨T,A,g,f,hA,hsep,hh⟩ := window_germ R hx he hY hZ m hM (V₀.contains j x hx) F
  refine ⟨T,A,g,f,hA,hsep,?_⟩
  filter_upwards [hh,(V₀.patch j x hx).isOpen.eventually_mem (V₀.contains j x hx)]
    with y hy hw
  intro hd hs
  rw [smoothNorm_eq R hd he hY hZ m F h.geometric (hM.geometric y hw),hy hw]

include hx in
theorem norm_smooth {V₀ : NormalWindows k₀} (h : AdaptedWindows V₀)
    (F : Projection (stableSystem hr) Q P) (u : Model d → ℝ)
    (hu : ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
      (_ : Smooth (P.curve j y).prestable.projection),
      u y = smoothNorm R hy he hY hZ m F h.geometric) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨T,A,g,f,_,_,hg⟩ := norm_germ R hx he hY hZ m h F
  obtain ⟨B,hB,M,hM,hp⟩ := h j x hx
  let D := V₀.patch j x hx
  have hd := V₀.contains j x hx
  have h₁ : ContDiffAt ℝ ∞ D.coeff x :=
    ((D.analytic _ hd).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun y => Complex.normSq (D.coeff y)) x := by
    simp only [Complex.normSq_eq_norm_sq]
    exact h₁.norm_sq ℂ
  have h₃ : Complex.normSq (D.coeff x) ≠ 0 :=
    (Complex.normSq_pos.mpr (D.window.nonzero hd)).ne'
  apply (((Display.full g A f).smooth.contDiffAt.exp).div h₂ h₃).congr_of_eventuallyEq
  filter_upwards [hu,hg,D.isOpen.eventually_mem hd] with y hy hg' hw
  have hs := smooth_in_window hM (hp inferInstance) hw
  exact (hy (D.inside hw) hs).trans (hg' (D.inside hw) hs)

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
