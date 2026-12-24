import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSliceMetric

/-! On nearby fibres a single frame computes the logarithm whenever the mark is avoided. -/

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

def ObservedValue (v : PowerPair G) (r : Fin S.size) (i : Fin I) (w : Model e) : Prop :=
  ∃ c : ℂ, (D r).Observed p w ((t r) w) i c ∧
    (J₀).value v r w = logValue v i ((t r) w) (m.normSq (D r).i w * Complex.normSq c)

theorem observed_value (v : PowerPair G) {r : Fin S.size} {z : ℂ}
    (hz : z ∈ (K r)) {i : Fin I} (hi : inFrame G ((t r) ((D r).a z)) i) :
    ∀ᶠ w in 𝓝 ((D r).a z), w ∈ (𝒟 r) →
      S.ObservedValue R hx p s hs he hY hZ m hS v r i w := by
  have hv := S.logarithmic_facts R hx p s hs he hY hZ hS
  filter_upwards [hv.2.2 r z hz i hi,S.norm_regular R hx p s hs m (Λ) hv.1 r z hz i hi,
    (J₀).value_germ v hz hi] with w h₁ h₂ h₃ hw
  refine ⟨(Λ) r i w,(h₁ hw).observed _ _ _ _ _ _,h₃.trans ?_⟩
  exact congrArg (fun c => logValue v i ((t r) w) (m.normSq (D r).i w * Complex.normSq c))
    (h₂.2 hw)

def ReadsSlice (v : PowerPair G) (r : Fin S.size) (q : Model d × ℂ) : Prop :=
  (t r) ((L r) q) ≫ pullback.fst pr p = (H r) q ∧
  ∃ i : Fin I, inFrame G ((t r) ((L r) q)) i ∧
    ((L r) q ∈ (𝒟 r) → S.ObservedValue R hx p s hs he hY hZ m hS v r i ((L r) q))

theorem reads_slice (v : PowerPair G) :
    ∀ᶠ y in 𝓝 x, ∀ r z, z ∈ (K r) → S.ReadsSlice R hx p s hs he hY hZ m hS v r (y, z) := by
  apply eventually_all.mpr
  intro r
  have h (z : ℂ) (hz : z ∈ (K r)) :
      ∀ᶠ q in 𝓝 (x,z), S.ReadsSlice R hx p s hs he hY hZ m hS v r q := by
    obtain ⟨i,hi⟩ := inFrame.exists_at G ((t r) ((D r).a z))
    have ht := ((D r).sheet_near R hx he hY hZ hz).1.continuousAt.tendsto
    rw [(D r).sheet_at R hx he hY hZ hz] at ht
    filter_upwards [(D r).along_sheet R hx p s hs he hY hZ hz,
      ht.eventually ((D r).lifted_open R hx p s hs hz hi),
      ht.eventually (S.observed_value R hx p s hs he hY hZ m hS v hz hi)] with w h₁ h₂ h₃
    exact ⟨h₁.1,i,h₂,h₃⟩
  exact (compact_germ (isCompact_closedBall _ _) h).mono fun y hy z hz => (hy z hz).self_of_nhds

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
