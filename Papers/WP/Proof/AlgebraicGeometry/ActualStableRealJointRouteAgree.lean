import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDelignePassageInner
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneWideRecenter

/-! Comparison of both cutoff fields with every prescribed smooth reading. -/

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

namespace Passage

variable (F : Projection (stableSystem hr) Q P) (R : P.Pairs)
    (i : Index Z) (j : Index Y) {x : Model d}

open Deligne Deligne.Symbol Deligne.Split.Vanishing Moving
open Fibre.System System.FrameGauge

local notation:max "pt " K₀:max => Spec (CommRingCat.of K₀)
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "π" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "C₀" => Pieces.curve P j x

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    [∀ a, LocallyOfFiniteType (Z a).ground]
    {V : Q.Pairs} (m : Hermitian.Metric (line V 0))
    {k₀ : DetFrames P} {W : NormalWindow k₀ j}

variable {B : Type} [CommRing B] {x₀ : Model d}
    (D : Symbol.Germ B (k₀ j) (P j).coordinates x₀)
    (q : Model e → Point (pullback (P.family j).family.prestable.projection D.p))
    (t : Fin (actualStableLogarithmicFiniteFrames_arbitraryBase
      (cartesianStableFamily (P.family j).family D.p)).size)
    (u : Model e → ℂ)

local notation "ρ" => pullback.fst π (Symbol.Germ.p D)
local notation "σ" => pullback.snd π (Symbol.Germ.p D)
local notation "Φ" => field (P := P) i j (Symbol.Germ.p D) q m t u

open Moving.FibreIntegral

theorem route_agree (hW : Evaluation.Realizes D W) {y : Model e}
    (ha : Away (P := P) j D.p (q y) → AtPoint F i j D.p q m t u y)
    (hq : q y ≫ σ = D.point x)
    (hx : x ∈ (P j).coordinates.domain) [Smooth (P.curve j x).prestable.projection]
    (hw : x ∈ W.domain) (T : System F (P.curve j x))
    {φ : ℝ → ℝ} {g' t' : Relative.Field (T.familyCover R hx he hY hZ)}
    (h : ReadsAt R hx he hY hZ m T hw g' t' φ)
    {l : Fin T.size} {w : ℂ} (hw' : w ∈ closedBall (0 : ℂ) (T.disk l).r) (hn : w ≠ 0)
    (hp : q y ≫ ρ = (T.disk l).point w ≫ pullback.fst π ((P j).coordinates.point x)) :
    (φ ∘ (Φ) (main D.seed.terms)) y = g'.val l (x,w) ∧
      (φ ∘ (Φ) (other D.seed.terms)) y = t'.val l (x,w) := by
  obtain ⟨hT,B',hB',p',hp',s',hs',hd',v',q',hv',h₁',h₂'⟩ := h
  have hi : asFamilyIso (𝟙 (C₀)) = Iso.refl _ := Iso.ext rfl
  have hv := FourEquations.window hW hw
  rw [← hi] at hv
  obtain ⟨h₁, h₂⟩ := FourEquations.compare (𝟙 (C₀)) hv hv'
  let α : (C₀) ⟶ (C₀) := 𝟙 _
  have hp₁ : q y ≫ ρ = ((T.disk l).point w ≫ α.iso.hom) ≫
      pullback.fst π ((P j).coordinates.point x) := by
    change _ = ((T.disk l).point w ≫ 𝟙 _) ≫ _
    rw [Category.comp_id, hp]
  exact ⟨cutoff_at F R i j D.p q m t u D.point (hW.projects x hw) hx p' s' hs'
    (𝟙 (C₀)) he hY hZ T hT ha hq hw' hn hp₁ h₁ h₁',
    cutoff_at F R i j D.p q m t u D.point (hW.projects x hw) hx p' s' hs'
    (𝟙 (C₀)) he hY hZ T hT ha hq hw' hn hp₁ h₂ h₂'⟩

end Passage
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
