import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarkJets
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFreshArc

/-! A first jet on the landing chart is an actual tangent of the chosen parametrization. -/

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

namespace Projection

open Fibre Tail

variable (hr : 2 < 2 * g + n) {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P)

theorem landing_jet
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (w : Jet.D ⟶ (F i).chart.W) (hw : Jet.red ≫ w = (F i).point z)
    (hea : w ≫ (F i).chart.span.right = Jet.base ≫
      (P (F.onIndex i)).coordinates.point (F.onChart i z)) :
    ∃ v, Jet.point ((F i).regular z hz) v = w := by
  let L := (F i).chart.span
  let A := (Q i).coordinates
  let B := (P (F.onIndex i)).coordinates
  let p := L.left ≫ A.projection
  let _ : Etale p := by
    let _ : Etale L.left := (F i).chart.etale
    let _ : Etale A.projection := A.etale
    unfold p
    infer_instance
  have hb : w ≫ p ≫ scalar e = Jet.base := by
    rw [show p = _ from rfl, Category.assoc, A.base]
    have hc : L.left ≫ (Q.family i).ground = L.right ≫ (P.family (F.onIndex i)).ground :=
      L.comm
    change w ≫ L.left ≫ (Q.family i).ground = Jet.base
    rw [hc, ← Category.assoc, show w ≫ L.right = _ from hea, Category.assoc]
    exact (congrArg (Jet.base ≫ ·) (B.ground_eq (F.mapsChart i hz))).trans
      (Category.comp_id _)
  have hep : ∀ᶠ x in 𝓝 z, (F i).point x ≫ p = param x := by
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    rw [show p = _ from rfl, ← Category.assoc, (F i).left x hx, A.section_eq x hx]
  exact Jet.exhaustive ((F i).regular z hz) p hep w hw hb

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
