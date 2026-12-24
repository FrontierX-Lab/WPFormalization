import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneBoundedSlice
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceHit
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneReplaceFields

/-! Compare a fixed cutoff with every wider cutoff in one neighbourhood of a smooth fibre. -/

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

local notation "H" r => Patch.familyPoint (D r) R hx he hY hZ

theorem slice_wider {v q : PowerPair G} {g f : Relative.Field (U S)}
    {η : ℝ → ℝ} {b : ℝ} (hη : Retains η b)
    {A : Relative.Curvature (U S)} (ha : S.Framed R hx he hY hZ m A)
    (hg : (J₀).Follows v g η) (hf : (J₀).Follows q f η)
    (hb : ∀ᶠ y in 𝓝 x, ∀ i z, (y, z) ∈ tsupport ((U S).weight i i) →
      ((∀ᶠ w in 𝓝 z, ‖(J₀).value v i ((L i) (y, w))‖ < b) ∧
        ((Display.full g A f).slice y).residual i z = 0) ∨
      ((∀ᶠ w in 𝓝 z, ‖(J₀).value q i ((L i) (y, w))‖ < b) ∧
        ((Display.full f A g).slice y).residual i z = 0)) :
    ∀ᶠ y in 𝓝 x, ∀ (hy : y ∈ (P j).coordinates.domain)
      (hs' : ∀ᶠ a in 𝓝 y, s a ≫ p = (P j).coordinates.point a)
      (_ : Smooth (P.curve j y).prestable.projection)
      (T : System F (P.curve j y)) (hT : T.Isolates (Set.range (P.curve j y).prestable.marks))
      (g' f' g₁ f₁ : Relative.Field (T.familyCover R hy he hY hZ))
      (A' : Relative.Curvature (T.familyCover R hy he hY hZ)) (ψ : ℝ → ℝ),
      let J := T.isolatedGauge R hy p s hs' he hY hZ m hT
      T.Framed R hy he hY hZ m A' →
      J.Follows v g' η → J.Follows q f' η → Retains ψ b →
      J.Follows v g₁ ψ → J.Follows q f₁ ψ →
      (Display.full g A f).potential y = (Display.full g₁ A' f₁).potential y := by
  filter_upwards [S.slice_heights R hx p s hs he hY hZ m hS ha hg hf,
    S.bounded_slice R hx p s hs he hY hZ m hS v hg hη,
    S.bounded_slice R hx p s hs he hY hZ m hS q hf hη,
    ha.slice_change_curvature S R hx he hY hZ m,S.regular_slices R hx he hY hZ,
    S.complete_slices R hx he hY hZ,hb] with y hs₀ hv hq hk h hc hr
  intro hy hs' hy' T hT g' f' g₁ f₁ A' ψ J ha' hg' hf' hψ hg₁ hf₁
  rw [hs₀ hy hs' hy' T hT g' f' A' ha' hg' hf']
  apply T.replace_fields R hy he hY hZ
  intro l w hw
  obtain ⟨i,z,hz,rfl,hn⟩ := h.hit hy T l (hc h) hw
  let δ := h.sliceChange hy T i l
  have hd (w) (hw : w ∈ δ.source) : DifferentiableAt ℂ δ w :=
    (h.analytic hy T i l hw).differentiableAt
  have hj := h.jacobian hy T i l hz
  have hm := hk h hy hy' T A' ha' i l z hz
  rcases hr i z (subset_tsupport _ hn) with ⟨ht,heq⟩|⟨ht,heq⟩
  · have h₀ := hv h hy hs' hy' T hT η hη g' hg' i l z hz ht
    have h₁ := hv h hy hs' hy' T hT ψ hψ g₁ hg₁ i l z hz ht
    exact Or.inl ⟨h₀.eq_of_nhds.symm.trans h₁.eq_of_nhds,zero_residual
      («L» := (Display.full g A f).slice y) (V := (Display.full g' A' f').slice y)
      (i := i) (l := l) δ hz hd hj h₀ hm heq⟩
  have h₀ := hq h hy hs' hy' T hT η hη f' hf' i l z hz ht
  have h₁ := hq h hy hs' hy' T hT ψ hψ f₁ hf₁ i l z hz ht
  exact Or.inr ⟨h₀.eq_of_nhds.symm.trans h₁.eq_of_nhds,zero_residual
    («L» := (Display.full f A g).slice y) (V := (Display.full f₁ A' g').slice y)
    (i := i) (l := l) δ hz hd hj h₁ hm heq⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
