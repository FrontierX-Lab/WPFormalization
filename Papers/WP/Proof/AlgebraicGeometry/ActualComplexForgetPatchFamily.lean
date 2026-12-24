import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchProduct
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAnalytic

/-! The moving marked position in the actual family, with prescribed central values. -/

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

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)

local notation "J" => F.onIndex D.i
local notation "A" => R J j

local notation "L" => MarkedChartSpan.right (ComparisonChart.span (Landing.chart (F D.i)))
local notation "M" => MarkedChartSpan.left (Pair.span A)
local notation "B" => pullback.fst L M
local notation "V" => pullback.snd L M

local notation "G" => Arrow.branch (gate D R hx)

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]

include he hY hZ

local notation "S" => sheet D R hx he hY hZ

def familyPoint (p : Model d × ℂ) : Point (P.family j).family.prestable.curve :=
  D.route R hx ((S) p) ≫ D.place R

local notation "H" => familyPoint D R hx he hY hZ

theorem family_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (H) (x, z) = D.disk.point z ≫ pullback.fst (P.family j).family.prestable.projection
      ((P j).coordinates.point x) := by
  rw [familyPoint,D.sheet_at R hx he hY hZ hz]
  exact D.route_at R hx hz

theorem family_base {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∀ᶠ w in 𝓝 (x, z), (H) w ≫ (P.family j).family.prestable.projection =
      (P j).coordinates.point w.1 := by
  obtain ⟨ha,hg⟩ := D.sheet_near R hx he hY hZ hz
  have ht := ha.continuousAt.tendsto
  rw [D.sheet_at R hx he hY hZ hz] at ht
  filter_upwards [ht.eventually (D.route_base R hx hz),hg] with y hy hy'
  rw [familyPoint,Category.assoc,hy,hy'.2.2.1]

theorem family_lift {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r)
    {T : Scheme.{0}} (u : T ⟶ (P.family j).family.prestable.curve) [IsOpenImmersion u]
    (v : Point T) (hv : (H) (x, z) = v ≫ u) :
    ∃ b : Model d × ℂ → Point T, AnalyticPoints b (x, z) ∧
      ∀ᶠ p in 𝓝 (x, z), b p ≫ u = (H) p := by
  let _ := (A).affine
  let _ := (P J).affine
  rw [familyPoint,D.sheet_at R hx he hY hZ hz] at hv
  obtain ⟨W,hW,l,r,b,hl,hb,hw⟩ := Position.immersed_lift (D.place R) (𝟙 _) u
    (D.route_analytic R hx hz) (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
    v (by rw [Category.comp_id]; exact hv)
  rw [Category.comp_id] at hl
  have ha := (D.sheet_near R hx he hY hZ hz).1
  have ht := ha.continuousAt.tendsto
  rw [D.sheet_at R hx he hY hZ hz] at ht
  refine ⟨fun w => b ((S) w) ≫ r,?_,?_⟩
  · apply AnalyticPoints.comp
    unfold AnalyticPoints RegularNear at *
    filter_upwards [ht.eventually hb,ha.eventually_analyticAt] with w hw ha'
    intro t
    exact (hw t).comp ha'
  filter_upwards [ht.eventually hw] with w hw
  rw [Category.assoc,← hl,← Category.assoc,hw]
  rfl
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
