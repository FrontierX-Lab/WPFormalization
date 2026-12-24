import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCommonHeight
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneRelativeDifference

/-! Local symmetry of the actual display and reversing the two ordered divisor pairs. -/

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

open Moving.FibreIntegral

variable {a : Index Y} {x : Model d} (S : System F (P.curve a x))
    (R : P.Pairs) (hx : x ∈ (P a).coordinates.domain)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve a x).prestable.projection]
    [∀ i, SmoothOfRelativeDimension d (Y i).ground]

include R hx he hY hZ

local notation "U" => familyCover S R hx he hY hZ


open Relative Relative.Density

theorem display_symmetry (f g : Relative.Field (U)) (A : Relative.Curvature (U)) :
    (Display.full f A g).potential =ᶠ[𝓝 x] (Display.full g A f).potential := by
  let t₀ : Fin 2 → Relative.Field (U) := ![f,g]
  filter_upwards [S.common_height R hx he hY hZ t₀ A] with y hy
  obtain ⟨K,v,_,_,_,he'⟩ := hy
  change (Display.full (t₀ 0) A (t₀ 1)).potential y = (Display.full (t₀ 1) A (t₀ 0)).potential y
  rw [he',he']
  exact Moving.Energy.symmetry _ _ _

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Evaluation

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n a b k l : ℕ} {F : StableMarkedCurveFamily (Spec (CommRingCat.of ℂ)) g n}
    {X : Triple F} {p : Data X k l} {q : Data X a b}

theorem SimplePair.reverse_allowed (hq : SimplePair q) (h : p.Allowed q.cubic q.quad) :
    q.Allowed p.cubic p.quad where
  cubic := hq.goodC
  quad := hq.goodQ
  cc := ⟨h.cc.right,h.cc.left⟩
  cq := ⟨h.qc.right,h.qc.left⟩
  qc := ⟨h.cq.right,h.cq.left⟩
  qq := ⟨h.qq.right,h.qq.left⟩

theorem SimplePair.reverse_value (hq : SimplePair q) (h : p.Allowed q.cubic q.quad) :
    outgoing (hq.reverse_allowed h) = incoming h := by
  unfold outgoing incoming
  rw [div_div_div_comm]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving.Evaluation
