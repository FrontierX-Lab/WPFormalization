import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceReading

/-! Compare logarithmic values with the system centred over the nearby parameter. -/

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

variable {y : Model d} (hy : y ∈ (P j).coordinates.domain)
    (hs' : ∀ᶠ a in 𝓝 y, s a ≫ p = (P j).coordinates.point a)
    [Smooth (P.curve j y).prestable.projection] (T : System F (P.curve j y))
    (hT : T.Isolates (Set.range (P.curve j y).prestable.marks))

local notation "E" l => System.patch T l
local notation "t₁" l => Patch.lifted (E l) R hy p s hs'
local notation "J₁" => System.isolatedGauge T R hy p s hs' he hY hZ m hT

theorem ReadsSlice.value (v : PowerPair G) {r : Fin S.size} {l : Fin T.size} {z w : ℂ}
    (h : S.ReadsSlice R hx p s hs he hY hZ m hS v r (y, z))
    (hw : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (heq : (H r) (y, z) = (T.disk l).point w ≫ pullback.fst pr ((P j).coordinates.point y)) :
    (J₀).value v r ((L r) (y, z)) = (J₁).value v l ((E l).a w) := by
  obtain ⟨ha,i,hi,hb⟩ := h
  have ht : (t₁ l) ((E l).a w) = (t r) ((L r) (y,z)) := by
    apply (cancel_mono (pullback.fst pr p)).mp
    exact ((E l).lifted_at R hy p s hs' hw).1.trans (ha.trans heq).symm
  have hj : inFrame G ((t₁ l) ((E l).a w)) i := ht.symm ▸ hi
  have ho := T.off_center R hy p s hs' hT hw hn
  have ho' : (L r) (y,z) ∈ (𝒟 r) := by
    simp only [Patch.awaySet, Set.mem_ofPred_eq, ht] at ho
    exact ho
  obtain ⟨b,hb',hv⟩ := hb ho'
  obtain ⟨c,hc,hv'⟩ := (T.observed_value R hy p s hs' he hY hZ m hT v hw hj).self_of_nhds ho
  rw [ht] at hc hv'
  rw [hv,hv',Patch.Observed.slice_metric (D r) p m (E l) hi hb' hc]

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
