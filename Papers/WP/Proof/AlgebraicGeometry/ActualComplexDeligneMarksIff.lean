import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWindowOpen

/-! Pointwise avoidance of sections after base change. -/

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

theorem marks_iff (hx : x ∈ (P j).coordinates.domain)
    {t : Point (C₀).prestable.curve} (h₀ : t ≫ (C₀).prestable.projection = 𝟙 _) :
    (t ≫ f₀) o ∈ outsideMarks (P := P) (j := j) base ↔
      t ∉ Set.range (C₀).prestable.marks := by
  let _ := (C₀).prestable.proper
  have := isClosedImmersion_of_comp_eq_id (P.family j).ground a₀ ((P j).coordinates.ground_eq hx)
  have he (i : Fin n) : (C₀).prestable.marks i ≫ f₀ = a₀ ≫ (base).prestable.marks i :=
    cartesianMarks_fst π a₀ _ (base).prestable.section_eq i
  change (t ≫ f₀) o ∉ (⋃ i, Set.range ((base).prestable.marks i)) ↔ _
  apply not_congr
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨i,u,hu⟩
    have hs := (base).prestable.section_eq i
    have ht : (t ≫ f₀) ≫ π = a₀ := by
      change t ≫ pullback.snd π a₀ = _ at h₀
      rw [Category.assoc,pullback.condition,← Category.assoc,h₀,Category.id_comp]
    have hu' : u = a₀ o := by
      rw [← ht,Scheme.Hom.comp_apply,← hu,← Scheme.Hom.comp_apply,hs]
      rfl
    refine ⟨i,ext_of_apply_closedPoint_eq (C₀).prestable.projection
      ((C₀).prestable.section_eq i) h₀ ?_⟩
    apply (f₀).isClosedEmbedding.injective
    change ((C₀).prestable.marks i ≫ f₀) o = (t ≫ f₀) o
    rw [he,Scheme.Hom.comp_apply,← hu']
    exact hu
  · rintro ⟨i,rfl⟩
    exact ⟨i,a₀ o,by rw [he]; rfl⟩

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
