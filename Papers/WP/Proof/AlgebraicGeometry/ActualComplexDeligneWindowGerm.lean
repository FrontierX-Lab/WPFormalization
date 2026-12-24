import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSmoothNorm
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceWider
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneUnrestrictedWindow

/-! On a neighbourhood in a smooth window the same display reads every canonical height. -/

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


set_option maxHeartbeats 1600000 in
-- Compare displays in dependent systems over the same affine family.
theorem window_germ (hW : Evaluation.Realizes M W) (hw : x ∈ W.domain)
    [hp : Smooth (cartesianStableFamily base M.p).prestable.projection]
    (F : Projection (stableSystem hr) Q P) :
    ∃ (T : System F (C₀)) (A : Relative.Curvature (U T)) (g f : Relative.Field (U T)),
      T.Framed R hx he hY hZ m A ∧ (U T).Separate g A f ∧
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ W.domain,
        letI := smooth_in_window hW hp hy
        smoothHeight R (W.inside hy) he hY hZ m F (hW.geometric y hy) =
          (Display.full g A f).potential y := by
  let _ := M.open_map
  have h : ∀ᶠ y in 𝓝 x, M.point y ≫ M.p = (P j).coordinates.point y :=
    (W.isOpen.eventually_mem hw).mono (fun y hy => hW.projects y hy)
  obtain ⟨T,ht⟩ := exists_window_system he hY hZ hw F (hW.geometric x hw)
  have hT := Isolates.marked T hw ht
  let J := T.isolatedGauge R hx M.p M.point h he hY hZ m hT
  obtain ⟨A,hA⟩ := T.nearby_curvature R hx he hY hZ m
  obtain ⟨b,hb⟩ := residual_window hW hw h J hA
  obtain ⟨η,hη,hk,h₀,hm⟩ := Relative.scalar_cutoff (b + 1)
  have he₀ : Retains η b := fun q hq => hm q (hq.trans_lt (lt_add_one _))
  obtain ⟨g,f,hsep,hg,hf,hr⟩ := hb η hη hk h₀ he₀
  refine ⟨T,A,g,f,hA,hsep,?_⟩
  filter_upwards [T.slice_wider R hx M.p M.point h he hY hZ m hT he₀ hA hg hf hr,
    h.eventually_nhds] with y heq hs
  intro hy
  let _ := smooth_in_window hW hp hy
  let hy' := W.inside hy
  obtain ⟨S,hu⟩ := exists_window_system he hY hZ hy F (hW.geometric y hy)
  have hS := Isolates.marked S hy hu
  let J' := S.isolatedGauge R hy' M.p M.point hs he hY hZ m hS
  obtain ⟨A',hA'⟩ := S.nearby_curvature R hy' he hY hZ m
  obtain ⟨g',f',hg',hf'⟩ := unrestricted_window hW hy hs J' η hη hk h₀
  obtain ⟨b',hb'⟩ := residual_window hW hy hs J' hA'
  apply smoothHeight_eq R hy' he hY hZ m (hW.geometric y hy)
  refine ⟨max b b',?_⟩
  intro ψ hψ hc hz hn
  obtain ⟨g₁,f₁,_,hg₁,hf₁,_⟩ := hb' ψ hψ hc hz (hn.mono (le_max_right _ _))
  exact ⟨S,A',hA',hS,B,inferInstance,M.p,M.open_map,M.point,hs,inferInstance,
    main M.seed.terms,other M.seed.terms,g₁,f₁,FourEquations.window hW hy,hg₁,hf₁,
    heq hy' hs inferInstance S hS g' f' g₁ f₁ A' ψ hA' hg' hf'
      (hn.mono (le_max_left _ _)) hg₁ hf₁⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
