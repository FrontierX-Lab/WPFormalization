import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarksIff

/-! Realize the complement of all moving sites by a single open on the total space. -/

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

open Deligne Deligne.Symbol Moving

variable {j : Index Y} {x : Model d} {k₀ : DetFrames P} {W : NormalWindow k₀ j}
local notation "C₀" => Pieces.curve P j x
local notation "o" => IsLocalRing.closedPoint ℂ

local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
variable {B : Type} [CommRing B]
variable {x₀ : Model d} (D : Symbol.Germ B (k₀ j) (P j).coordinates x₀)
local notation "G" => cartesianStableFamily base D.p

set_option quotPrecheck false
local notation "a₀" => (P j).coordinates.point x
local notation "f₀" => pullback.fst π a₀

theorem window_iff (hr : 2 < 2 * g + n) (hW : Evaluation.Realizes D W)
    (hx : x ∈ (P j).coordinates.domain) (hw : x ∈ W.domain)
    {t : Point (C₀).prestable.curve} (h₀ : t ≫ (C₀).prestable.projection = 𝟙 _) :
    (t ≫ f₀) o ∈ windowOpen D ↔ t ∉ windowSites hw := by
  let _ := D.open_map
  have hp := hW.projects x hw
  have hc : (t ≫ f₀) ≫ π = D.point x ≫ D.p := by
    change t ≫ pullback.snd π a₀ = _ at h₀
    rw [Category.assoc,pullback.condition,← Category.assoc,h₀,Category.id_comp,hp]
  let s : Point (G).prestable.curve := pullback.lift (t ≫ f₀) (D.point x) hc
  have hs : s ≫ pullback.fst π D.p = t ≫ f₀ := pullback.lift_fst _ _ _
  let L := D.seed.terms
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hW.equations x hw
  obtain ⟨g₁,g₂,g₃,g₄⟩ := hW.geometric x hw
  let q := W.solution x hw
  let X := (k₀ j).read ((P j).coordinates.point x)
  have hA := support_iff D.p hp hr (main L).cubic _ h₁ (by decide) X q.norm.allowed.cubic g₁ h₀ hs
  have hB := support_iff D.p hp hr (main L).quad _ h₂ (by decide) X q.norm.allowed.quad g₂ h₀ hs
  have hC := support_iff D.p hp hr (other L).cubic _ h₃ (by decide) X q.hH g₃ h₀ hs
  have hD := support_iff D.p hp hr (other L).quad _ h₄ (by decide) X q.hI g₄ h₀ hs
  have hE : (t ≫ f₀) o ∈ pullback.fst π D.p '' (divOpen D : Set (G).prestable.curve) ↔
      s o ∈ divOpen D := by
    rw [← hs,Scheme.Hom.comp_apply]
    constructor
    · rintro ⟨u,hu,he⟩
      rwa [← (pullback.fst π D.p).isOpenEmbedding.injective he]
    exact fun h => ⟨_,h,rfl⟩
  change (_ ∈ pullback.fst π D.p '' (divOpen D : Set (G).prestable.curve) ∧
    (t ≫ f₀) o ∈ outsideMarks (P := P) (j := j) base) ↔ _
  rw [hE,marks_iff hx h₀]
  simp only [windowSites,Evaluation.locus,Set.mem_union,not_or,hA,hB,hC,hD]
  rfl

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
