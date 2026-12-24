import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkLocus

/-! Pull the old conormal back to the moving canonical line. -/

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


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open Deligne.Adjunction

local notation "Q₁" => Pieces.family Q D.i
local notation "L₁" => MarkedChartSpan.left E₁

variable {N : Type} [CommRing N]


open WP.Geometry.ModuleHomSheaf.UnitPullback
local notation "Pbk" => Scheme.Modules.pullback
local notation "K₁" => actualStableCanonicalModuleLine_arbitraryBase G

variable [Smooth (cartesianStableFamily (P.family j).family p).prestable.projection]

set_option maxHeartbeats 1800000 in
-- Compare both pullbacks by means of the moving graph of the contracted point.
theorem conormal_comparison (r : pt N ⟶ pullback L M) (a : pt N ⟶ pullback pr p)
    (h : r ≫ D.place R = a ≫ ρ) (ht : D.Tested ((r ≫ B₁) ≫ L₁)) :
    letI := reduced_piece Q D.i
    let m := (r ≫ B₁) ≫ L₁
    let q := pullback.snd σ (a ≫ σ)
    let b := graphPoint G a
    ∃ (f : pullback σ (a ≫ σ) ⟶ (removed hr Q₁).family.prestable.curve)
      (he : b ≫ f = m ≫ mark hr Q₁),
      IsPullback f q (removed hr Q₁).family.prestable.projection m ∧
      IsIso (conormalMap (mark hr Q₁) b f m he) ∧
      Nonempty ((Pbk m).obj (conormal (mark hr Q₁)) ≅ (Pbk a).obj K₁) := by
  let _ := reduced_piece Q D.i
  let _ := (P.family j).family.prestable.proper
  let q := pullback.snd σ (a ≫ σ)
  let b := graphPoint G a
  let m := (r ≫ B₁) ≫ L₁
  have hb : b ≫ q = 𝟙 _ := graph_snd G a
  let _ : IsClosedImmersion (b ≫ q) := by rw [hb]; infer_instance
  let _ : IsClosedImmersion b := IsClosedImmersion.of_comp _ q
  obtain ⟨f,hf,he,_⟩ := D.family_bridge R p r a h q _
    (IsPullback.of_hasPullback σ (a ≫ σ)) b hb (graph_fst G a)
  have hI := ht q b f hb hf he
  refine ⟨f, he, hf, hI, ⟨?_⟩⟩
  exact asIso (conormalMap (mark hr Q₁) b f m he) ≪≫ diagonalAdjunction G a

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
