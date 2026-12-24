import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckLiftMark

/-! Only the attaching point can obstruct a vertical first-order lift. -/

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


open Smoothing
theorem vertical_contract (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain) (t : Fin n)
    (h : F.density i t z = 0) :
    let A := (Q i).coordinates
    let B := (Q.family i).family
    let D := model (stableSystem hr) Q i
    ∃ v, fderiv ℂ (F.density i t) z v ≠ 0 ∧
      ∀ y : Point B.prestable.curve, y ≫ B.prestable.projection = A.point z →
        ¬ liftable B (A.analytic z hz) y v → y ≫ D.c = A.point z ≫ D.old.prestable.marks t := by
  let _ := (Q i).affine
  let _ := reduced_piece Q i
  let A := (Q i).coordinates
  let B := (Q.family i).family
  let D := model (stableSystem hr) Q i
  let L := (F i).chart.span
  let _ := chart_reduced D.old
  obtain ⟨v,hv,hn⟩ := F.density_witness hr hY hZ i hz t h
  let w := Jet.point ((F i).regular z hz) v
  have hw : Jet.red ≫ w = (F i).point z := Jet.point_red _ _
  have hw' : w ≫ L.left = Jet.point (A.analytic z hz) v := by
    exact Jet.point_comp _ _ L.left
      ((A.isOpen.eventually_mem hz).mono (fun _ hy => (F i).left _ hy)) _
  refine ⟨v,hn,?_⟩
  intro y hy hno
  by_contra hneq
  have he : (y ≫ D.c) ≫ D.old.prestable.projection = (Jet.red ≫ w) ≫ L.left := by
    rw [Category.assoc,D.over_base,hy,hw]
    exact ((F i).left z hz).symm
  obtain ⟨u,hu,hu'⟩ := lift_fixed_jet L w hv _ he
  have haway : y ≫ D.c ≠ (y ≫ B.prestable.projection) ≫ B.prestable.marks 0 ≫ D.c := by
    rw [show y ≫ B.prestable.projection = _ from hy]
    exact fun h' => hneq (h'.trans ((F.zero_iff hr i t hz).mp h))
  obtain ⟨r,hr₀,hr'⟩ := pull_away D (system_away g n g n hr (Q.family i)) y haway u hu
  apply hno
  refine ⟨r,hr₀,?_⟩
  change r ≫ B.prestable.projection = Jet.point (A.analytic z hz) v
  rw [← D.over_base,← Category.assoc,hr']
  exact hu'.trans hw'

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
