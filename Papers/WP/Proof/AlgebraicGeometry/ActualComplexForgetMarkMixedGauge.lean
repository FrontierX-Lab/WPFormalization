import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkMixedAway
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelativeDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskCrossDensity

/-! Metric compatibility of isolated gauges from different families of disks. -/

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
    (S T : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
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
local notation "N" r:max l:max => Patch.cross (D r) (T.patch l) R hx he hY hZ

local notation "𝒟" r => Patch.awaySet (D r) R hx p s hs
local notation "A₀" r => Patch.extendAway (D r) R hx p s hs

variable [IsOpenImmersion p]
    [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]


local notation "C₀" => Pieces.curve P j x
local notation "Λ" => fun r => Patch.logarithmic (D r) R hx p s hs


local notation "E" l => System.patch T l
local notation "K₁" l => closedBall (0 : ℂ) (Disk.r (T.disk l))
local notation "t₁" l => Patch.lifted (E l) R hx p s hs
local notation "L₁" l => Patch.sheet (E l) R hx he hY hZ
local notation "𝒟₁" l => Patch.awaySet (E l) R hx p s hs
local notation "A₁" l => Patch.extendAway (E l) R hx p s hs
local notation "Λ₁" => fun l => Patch.logarithmic (E l) R hx p s hs

variable (hS : S.Isolates (Set.range (P.curve j x).prestable.marks))
    (hT : T.Isolates (Set.range (P.curve j x).prestable.marks))

local notation "H₀" => System.isolatedGauge S R hx p s hs he hY hZ m hS
local notation "H₁" => System.isolatedGauge T R hx p s hs he hY hZ m hT

theorem mixed_metric (r : Fin S.size) (l : Fin T.size) (z : ℂ)
    (hz : z ∈ (S.disk r).overlap (T.disk l))
    (i : Fin I) (hi : inFrame G ((t r) ((D r).a z)) i) :
    ∀ᶠ w in 𝓝 (x, z),
      m.normSq (D r).i ((L r) w) * Complex.normSq ((H₀).b r i ((L r) w)) =
        m.normSq (E l).i ((L₁ l) ((N r l) w)) *
          Complex.normSq ((H₁).b l i ((L₁ l) ((N r l) w))) := by
  let u := (S.disk r).transfer (T.disk l) z
  obtain ⟨hu,hu'⟩ := (S.disk r).moves (T.disk l) hz
  have hr := ball_subset_closedBall hz.1
  have hl : u ∈ K₁ l := ball_subset_closedBall hu
  have hN := ((D r).cross_overlap (E l) R hx he hY hZ hz).1
  have hq := (D r).lifted_change R hx p s hs (E l) he hY hZ hz
  have he' := (D r).cross_at (E l) R hx he hY hZ hr hl hu'
  have hL := (D r).sheet_at R hx he hY hZ hr
  have hR := (E l).sheet_at R hx he hY hZ hl
  have ht : (t₁ l) ((E l).a u) = (t r) ((D r).a z) := by
    rw [← hR, ← hL, ← he']
    exact hq.self_of_nhds.1
  have hj : inFrame G ((t₁ l) ((E l).a u)) i := ht.symm ▸ hi
  have hy := ((D r).sheet_near R hx he hY hZ hr).1
  have hx' := ((E l).sheet_near R hx he hY hZ hl).1
  have ht' : AnalyticAt ℂ ((L₁ l) ∘ (N r l)) (x, z) := by
    refine AnalyticAt.comp ?_ hN
    rw [he']
    exact hx'
  have hl₀ := hy.continuousAt.tendsto
  have hr₀ := ht'.continuousAt.tendsto
  rw [hL] at hl₀
  rw [Function.comp_apply,he',hR] at hr₀
  let val (a : Fin S.size) := fun v => m.normSq (D a).i v *
    Complex.normSq ((A₀ a) ((Λ) a i) v)
  let val' (a : Fin T.size) := fun v => m.normSq (E a).i v *
    Complex.normSq ((A₁ a) ((Λ₁) a i) v)
  have h := (S.logarithmic_facts R hx p s hs he hY hZ hS).1
  have h' := (T.logarithmic_facts R hx p s hs he hY hZ hT).1
  have hm := S.mixed_away T R hx p s hs he hY hZ m hS hT
  have hd := (S.extend_facts R hx p s hs (Λ) h r z hr i hi).2.2.1
  apply (D r).sheet_identity R hx p s hs he hY hZ hr hd
    (val r ∘ (L r)) (val' l ∘ (L₁ l) ∘ (N r l))
  filter_upwards [hl₀.eventually (S.norm_regular R hx p s hs m (Λ) h r z hr i hi),
    hr₀.eventually (T.norm_regular R hx p s hs m (Λ₁) h' l u hl i hj),
    hy.eventually_analyticAt,ht'.eventually_analyticAt,hq,hm r l z hz i hi]
    with w hv hw hv' hw' ht₀ hh
  refine ⟨hv.1.comp hv'.continuousAt,hw.1.comp hw'.continuousAt,?_⟩
  intro h₁
  have h₂ : (L₁ l) ((N r l) w) ∈ (𝒟₁ l) := by
    simp only [Patch.awaySet,Set.mem_ofPred_eq,ht₀.1]
    exact h₁
  simp only [val,val',Function.comp_apply]
  have hg := hw.2 h₂
  simp only [Function.comp_apply] at hg
  rw [hv.2 h₁,hg]
  exact hh h₁

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
