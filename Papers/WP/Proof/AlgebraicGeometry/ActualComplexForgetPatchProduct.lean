import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchAnchor

/-! Moving a patch over one common target chart, with both coordinate identities. -/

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

local notation "G" => Arrow.branch (gate D R hx)

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]

include he hY hZ

def sheet (w : Model d × ℂ) := D.thicken he hY hZ (D.back R hx w.1,w.2)

local notation "U" => sheet D R hx he hY hZ

theorem sheet_at {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    (U) (x,z) = D.a z := by
  rw [sheet,D.back_at R hx,D.thicken_at he hY hZ hz]

theorem sheet_near {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    AnalyticAt ℂ (U) (x,z) ∧ ∀ᶠ w in 𝓝 (x,z),
      (U) w ∈ (Q D.i).coordinates.domain ∧
      F.onChart D.i ((U) w) = D.back R hx w.1 ∧
      (G).change (F.onChart D.i ((U) w)) = w.1 ∧ D.b ((U) w) = w.2 := by
  let a := fun t : Model d × ℂ => (D.back R hx t.1,t.2)
  have ha : AnalyticAt ℂ a (x,z) :=
    ((D.back_near R hx).1.comp analyticAt_fst).prod analyticAt_snd
  have heq : a (x,z) = (D.x,z) := Prod.ext (D.back_at R hx) rfl
  obtain ⟨hf,hi⟩ := D.thicken_near he hY hZ hz
  rw [← heq] at hf hi
  have hu : AnalyticAt ℂ (U) (x,z) := hf.comp ha
  have hm : (U) (x,z) ∈ (Q D.i).coordinates.domain := by
    rw [D.sheet_at R hx he hY hZ hz]
    exact D.lands _
  refine ⟨hu,?_⟩
  filter_upwards [hu.continuousAt.eventually ((Q D.i).coordinates.isOpen.eventually_mem hm),
    ha.continuousAt.eventually hi,
    (continuous_fst.tendsto (x,z)).eventually (D.back_near R hx).2] with t ht ht' hg
  have hp : F.onChart D.i ((U) t) = D.back R hx t.1 := congrArg Prod.fst ht'
  exact ⟨ht,hp,(congrArg (G).change hp).trans hg,congrArg Prod.snd ht'⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
