import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAnalyticCoordinate

/-! Transversality of the actual collision section in the kernel of the forgetful differential. -/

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

open Fibre

variable {P : Pieces Y d} {Q : Pieces Z e}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)

theorem vertical (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    {C : StableMarkedCurveFamily k g n} [Smooth C.prestable.projection]
    (u : P.curve (F.onIndex i) (F.onChart i z) ⟶ C)
    (h : F.density i t z = 0) :
    ∃ v : Model e, fderiv ℂ (F.onChart i) z v = 0 ∧ fderiv ℂ (F.density i t) z v ≠ 0 := by
  have hm : (F.fixed i hz u).point = C.prestable.marks t :=
    ((F.fixed i hz u).point_eq_iff t).mpr ((F.zero_iff hr i t hz).mp h)
  obtain ⟨w,hw,ha,hn⟩ := Jet.projected hr F hY hZ i hz t u hm
  let L := (F i).chart.span
  let A := (Q i).coordinates
  let B := (P (F.onIndex i)).coordinates
  let p := L.left ≫ A.projection
  let q := L.right ≫ B.projection
  let _ : Etale p := by
    let _ : Etale L.left := (F i).chart.etale
    let _ : Etale A.projection := A.etale
    unfold p
    infer_instance
  have hb : w ≫ p ≫ scalar e = Jet.base := by
    rw [show p = _ from rfl,Category.assoc,A.base]
    have hc : L.left ≫ (Q.family i).ground = L.right ≫ (P.family (F.onIndex i)).ground :=
      L.comm
    change w ≫ L.left ≫ (Q.family i).ground = Jet.base
    rw [hc,← Category.assoc,show w ≫ L.right = _ from ha,Category.assoc]
    exact (congrArg (Jet.base ≫ ·) (B.ground_eq (F.mapsChart i hz))).trans
      (Category.comp_id _)
  have hep : ∀ᶠ x in 𝓝 z, (F i).point x ≫ p = param x := by
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    rw [show p = _ from rfl,← Category.assoc,(F i).left x hx,A.section_eq x hx]
  have heq : ∀ᶠ x in 𝓝 z, (F i).point x ≫ q = param (F.onChart i x) := by
    filter_upwards [A.isOpen.mem_nhds hz] with x hx
    rw [show q = _ from rfl,← Category.assoc,(F i).right x hx]
    exact B.section_eq _ (F.mapsChart i hx)
  have he : w ≫ q = Jet.base ≫ param (F.onChart i z) := by
    rw [show q = _ from rfl,← Category.assoc,show w ≫ L.right = _ from ha,Category.assoc]
    exact congrArg (Jet.base ≫ ·) (B.section_eq _ (F.mapsChart i hz))
  let H := (F i).regular z hz
  obtain ⟨v,hv⟩ := Jet.exhaustive H p hep w hw hb
  subst w
  refine ⟨v,Jet.zero_direction H v q (F.onChart i) heq
    (F.analytic i z hz).differentiableAt he,?_⟩
  intro h₀
  apply Jet.read_ne _ _ hn
  rw [Jet.point_value]
  exact TrivSqZeroExt.ext h h₀

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
