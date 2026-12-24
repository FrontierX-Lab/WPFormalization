import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetSpanComposition

/-! A common curve recording the square between the four actual comparison schemes. -/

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

variable {A B D E : Family g n} {V W X T : Scheme.{0}}
    (C : MarkedChartSpan A.ground B.ground A.family B.family W)
    (L : MarkedChartSpan A.ground D.ground A.family D.family V)
    (R : MarkedChartSpan B.ground E.ground B.family E.family X)
    (u : T ⟶ W) (v : T ⟶ V) (w : T ⟶ X)

structure Joined where
  span : MarkedChartSpan D.ground E.ground D.family E.family T
  left : span.left = v ≫ L.right
  right : span.right = w ≫ R.right
  parent : span.curve ⟶ C.curve
  first : span.curve ⟶ L.curve
  second : span.curve ⟶ R.curve
  parentBase : parent ≫ C.projection = span.projection ≫ u
  firstBase : first ≫ L.projection = span.projection ≫ v
  secondBase : second ≫ R.projection = span.projection ≫ w
  one : first ≫ L.toLeft = parent ≫ C.toLeft
  two : first ≫ L.toRight = span.toLeft
  three : second ≫ R.toLeft = parent ≫ C.toRight
  four : second ≫ R.toRight = span.toRight

set_option maxHeartbeats 1100000 in
-- Compose the two reindexed comparisons, retaining all maps to the three input curves.
theorem join (hl : u ≫ C.left = v ≫ L.left) (hr : u ≫ C.right = w ≫ R.left) :
    Nonempty (Joined C L R u v w) := by
  obtain ⟨I,a,b,h₁,h₂,ha,hb,ea,eb,hab⟩ := compose (A := D) (B := A) (D := B)
    ((L.reindex v).flip) (C.reindex u) hl.symm
  obtain ⟨J,s,t,h₃,h₄,hs,ht,es,et,hst⟩ := compose (A := D) (B := B) (D := E)
    I (R.reindex w) (h₂.trans hr)
  refine ⟨⟨J,h₃.trans h₁,h₄,
    s ≫ b ≫ pullback.fst C.projection u,
    s ≫ a ≫ pullback.fst L.projection v,
    t ≫ pullback.fst R.projection w,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · change b ≫ pullback.snd C.projection u = I.projection at hb
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc b,hb,
      ← Category.assoc,hs]
  · change a ≫ pullback.snd L.projection v = I.projection at ha
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc a,ha,
      ← Category.assoc,hs]
  · change t ≫ pullback.snd R.projection w = J.projection at ht
    rw [Category.assoc,pullback.condition,← Category.assoc,ht]
  · simp only [Category.assoc]
    exact congrArg (s ≫ ·) hab
  · rw [Category.assoc,Category.assoc]
    exact (congrArg (s ≫ ·) ea).trans es
  · rw [Category.assoc,Category.assoc,Category.assoc]
    exact hst.symm.trans (congrArg (s ≫ ·) eb.symm)
  · rw [Category.assoc]
    exact et

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
