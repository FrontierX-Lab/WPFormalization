import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkSpan
/-! Simultaneous comparison of the two old families, their marks and the moving section. -/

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

set_option maxHeartbeats 1600000 in
-- Paste the two comparison spans and simultaneously identify all original sections.
theorem family_bridge {U V : Scheme.{0}} (r : U ⟶ pullback L M) (a : U ⟶ pullback pr p)
    (h : r ≫ D.place R = a ≫ ρ) (l : V ⟶ U) (v : V ⟶ pullback pr p)
    (hv : IsPullback v l σ (a ≫ σ)) (b : U ⟶ V) (hb : b ≫ l = 𝟙 _) (ha : b ≫ v = a) :
    letI := reduced_piece Q D.i
    let m := (r ≫ B₁) ≫ (E₁).left
    ∃ f : V ⟶ (removed hr (Q.family D.i)).family.prestable.curve,
      IsPullback f l (removed hr (Q.family D.i)).family.prestable.projection m ∧
      b ≫ f = m ≫ mark hr (Q.family D.i) ∧
      ∀ (i : Fin n) (t' : U ⟶ V), t' ≫ l = 𝟙 _ →
        t' ≫ v = (a ≫ σ) ≫ (G).prestable.marks i →
          t' ≫ f = m ≫ (removed hr (Q.family D.i)).family.prestable.marks i := by
  let _ := reduced_piece Q D.i
  have h₁ : (a ≫ σ) ≫ p = (r ≫ V₁) ≫ (E₂).right := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ← h,
      Category.assoc, D.place_base, Category.assoc]
  have he := hv.paste_horiz (IsPullback.of_hasPullback pr p)
  rw [h₁] at he
  obtain ⟨g, hg, hl, hp⟩ := through E₂ l (r ≫ V₁) _ he
  have h₂ : (r ≫ V₁) ≫ M = (r ≫ B₁) ≫ L := by
    rw [Category.assoc, Category.assoc, pullback.condition]
  rw [h₂] at hp
  obtain ⟨f, hf, hk, hq⟩ := through E₁ l (r ≫ B₁) _ hp
  have hs : b ≫ g = r ≫ D.relay R := by
    apply across E₂ l _ _ hg hl hb
    · rw [Category.assoc, D.relay_base]
    rw [← Category.assoc, ha, Category.assoc, ← h]
    rfl
  have ht : b ≫ f = (r ≫ B₁) ≫ F.carrier D.i := by
    apply across E₁ l _ _ hf hk hb
    · rw [Category.assoc, F.carrier_base, Category.comp_id]
    rw [← Category.assoc, hs, Category.assoc, D.relay_left, ← Category.assoc, Category.assoc]
    rfl
  refine ⟨_, hq, ?_, ?_⟩
  · rw [← Category.assoc, ht, Category.assoc, F.carrier_left]
    simp only [Category.assoc]
  intro i t' h₃ h₄
  apply across_mark E₁ l _ _ hf hk h₃
  rw [← h₂]
  apply across_mark E₂ l _ _ hg hl h₃
  rw [← h₁, ← Category.assoc, h₄, Category.assoc]
  exact congrArg ((a ≫ σ) ≫ ·) (pullback.lift_fst _ _ _)

end Patch
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
