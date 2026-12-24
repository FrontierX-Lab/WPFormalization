import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOffCenter

/-! On a noncentral marked disk the distinguished logarithm is taken on the actual fixed fibre. -/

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
local notation "G" => cartesianStableFamily base p
local notation "I" => ActualStableLogarithmicFiniteFramesArbitraryBase.size
  (actualStableLogarithmicFiniteFrames_arbitraryBase G)
local notation "D" r => System.patch S r
local notation "K" r => closedBall (0 : ℂ) (Disk.r (S.disk r))
local notation "t" r => Patch.lifted (D r) R hx p s hs
local notation "L" r => Patch.sheet (D r) R hx he hY hZ
local notation "N" r:max l:max => Patch.cross (D r) (D l) R hx he hY hZ


open Deligne Deligne.Symbol Moving Moving.FibreIntegral Moving.FibreIntegral.Relative
open Relative.Density Plane FrameGauge

local notation "C₀" => Pieces.curve P j x
local notation "U" T => familyCover T R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "H₀" => cartesianStableFamily G (s x)

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]
    (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "J₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
open Vertical

theorem point_log {r : Fin S.size} {z : ℂ} (hz : z ∈ (K r)) (hn : z ≠ 0) :
    let D₀ := D r
    let y := D₀.a z
    ∃ (hy : y ∈ (Q D₀.i).coordinates.domain)
      (u : P.curve (F.onIndex D₀.i) (F.onChart D₀.i y) ⟶ (H₀))
      (i : Fin I) (w : ℂ),
      let B₀ := F.fixed D₀.i hy u
      let a := B₀.point ≫ pullback.fst (G).prestable.projection (s x)
      a = (t r) y ∧ inFrame G a i ∧ logNumber G (s x) B₀ ((Q D₀.i).frames 0) i w ∧
      ∀ v : PowerPair G, (J₀).value v r y =
        logValue v i a (m.normSq D₀.i y * Complex.normSq w) := by
  obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
  have hv := S.logarithmic_facts R hx p s hs he hY hZ hS
  have h₀ := S.off_center R hx p s hs hS hz hn
  have h₁ := (hv.2.2 r z hz i hi).self_of_nhds h₀
  have h₂ := (S.norm_regular R hx p s hs m (Λ) hv.1 r z hz i hi).self_of_nhds.2 h₀
  have h₃ := h₁.observed _ _ _ _ _ _
  have hbase : (t r) ((D r).a z) ≫ pullback.snd pr p = s x :=
    ((D r).lifted_at R hx p s hs hz).2
  have h₅ (q : k ⟶ pt B) (hq : (t r) ((D r).a z) ≫ pullback.snd pr p = q) :
      ∃ (hy : (D r).a z ∈ (Q (D r).i).coordinates.domain)
        (u : P.curve (F.onIndex (D r).i) (F.onChart (D r).i ((D r).a z)) ⟶
          cartesianStableFamily (G) q),
        (t r) ((D r).a z) = (F.fixed (D r).i hy u).point ≫
          pullback.fst (G).prestable.projection q ∧
        logNumber G q (F.fixed (D r).i hy u) ((Q (D r).i).frames 0) i
          ((Λ) r i ((D r).a z)) := by
    subst q
    exact h₃
  obtain ⟨hy,u,heq,h₄⟩ := h₅ _ hbase
  refine ⟨hy,u,i,(Λ) r i ((D r).a z),heq.symm,heq ▸ hi,h₄,?_⟩
  intro v
  rw [← heq,((J₀).value_germ v hz hi).self_of_nhds]
  exact congrArg (fun c => logValue v i ((t r) ((D r).a z))
    (m.normSq (D r).i ((D r).a z) * Complex.normSq c)) h₂

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
