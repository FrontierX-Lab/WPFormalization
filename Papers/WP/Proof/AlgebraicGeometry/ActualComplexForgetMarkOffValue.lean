import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkOriginal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkDense

/-! The actual scalar quotient agrees with the intrinsic value off the marked sections. -/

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



local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁
open Deligne.Adjunction


open Deligne.Split.Vanishing
local notation "𝒜" => actualStableLogarithmicFiniteFrames_arbitraryBase G
local notation "𝒳" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G)
local notation "𝒪" => charts G
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G
variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

variable [IsOpenImmersion p]
local notation "away" => Patch.awaySet D R hx p s hs

set_option maxHeartbeats 1500000 in
-- Read both original frames, the prescribed route and the contraction on the common graph.
theorem chartedAt.off {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {i : Fin (𝒜).size} {u : Model e → ℂ}
    (h : D.chartedAt R hx p s hs i z u) :
    ∀ᶠ y in 𝓝 (D.a z), y ∈ away → D.LogValue R hx p s hs y i (u y) := by
  let _ := reduced_piece Q D.i
  let _ := separated G
  obtain ⟨V,hl,m,ht,hc,hv,_⟩ := h
  let c := inclusion G V (actualOpenFrameSections m le_rfl)
    (actualOpenFrameSections ((𝒜).frame i) hl)
  obtain ⟨N,hN,r,l,b,f,he,hq,hi,hf,hp,_,hh⟩ := hv
  let a := l ≫ V.val.ι
  let E := onGraph p V m l
  filter_upwards [hh,D.lifted_open R hx p s hs hz ht,
    (Q D.i).coordinates.isOpen.eventually_mem (D.lands z)] with y hy hy' hQ
  intro ho
  obtain ⟨hb,hb',ha,hx'⟩ := hy
  let z' := (t) y ≫ σ
  have hz' : b y ≫ a ≫ σ = z' := by rw [← Category.assoc,ha]
  obtain ⟨u',hu,hR,hval⟩ := D.read_route R hx p hQ r a (b y) z' hp hb hb' hz' f hf hq he hi E
  let W := F.fixed D.i hQ u'
  have hw : (t) y = W.point ≫ pullback.fst σ z' := ha.symm.trans hu
  refine ⟨hQ,u',hR,hw,?_⟩
  have ht' : ⊤ ≤ (W.point ≫ pullback.fst σ z') ⁻¹ᵁ V.val := hw ▸ hy'
  have hframe : inFrame G (W.point ≫ pullback.fst σ z') i := fun _ h => hl (ht' h)
  have hread := Omega.Reads.pull m (onGraph_reads p V m l) (b y) hu
  have hv : actualMarkedOpenEvaluation ((t) y) V.val hy' c =
      actualMarkedOpenEvaluation (W.point ≫ pullback.fst σ z') V.val ht' c :=
    (reading_eq c hy').symm.trans ((congrArg (reading V.val c) hw).trans (reading_eq c ht'))
  apply logNumber.of_ratio G z' W ((Q D.i).frames 0) hframe hl ht' m _ hread
  · exact fun h' => ho ((test G _ V hy' c hc).mp (hv.trans h'))
  rw [← hval,hx',markValue,reading_eq c hy']
  exact congrArg (· * u y) hv

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
