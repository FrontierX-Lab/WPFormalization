import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckSimple
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLocalPair
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickOne
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointDropComparison

/-! A node contracting to a marked point lies on the actual collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop

open ComplexEtale Forget Forget.Fibre Pieces Clutch.Contract
open Collision (stable_succ)
open WP.Geometry.Prestable

attribute [local instance] finiteType PointedPrestableFamily.lfp

variable {g n : ℕ} (hr : 2 < 2 * g + n)
    (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "Q" => source hr
local notation "D₀" => Projection.model (stableSystem hr) (source hr) i
local notation "G" => StableMarkedFamilyOver.family (Pieces.family (source hr) i)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "j₁" => complexify (WP.dimension g (n + 1))

theorem node_section (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (p : Point (G).prestable.curve) (hp : p o ∉ (G).prestable.projection.smoothLocus)
    (he : p ≫ (D₀).c = (Q i).coordinates.point x ≫ (D₀).old.prestable.marks t) :
    (sectionAt hr t).coord i ((j₁).symm x) = 0 := by
  let _ := reduced_piece (Q) i
  let _ := (D₀).old.prestable.proper
  let z := (Q i).coordinates.point x
  let s := (G).prestable.marks 0 ≫ (D₀).c
  have hs : s ≫ (D₀).old.prestable.projection = 𝟙 _ := by
    rw [show s = _ from rfl,Category.assoc,(D₀).over_base,(G).prestable.section_eq]
  change (forget hr).density i t ((j₁) ((j₁).symm x)) = 0
  rw [ContinuousLinearEquiv.apply_symm_apply,(forget hr).zero_iff hr i t hx]
  by_contra hn
  have ha : Away (D₀).c s := system_away g n g n hr ((Q).family i)
  have h : p = z ≫ (G).prestable.marks t.succ := by
    apply ha
    · rw [Category.assoc,(D₀).marks,he]
    intro w
    rw [← Scheme.Hom.comp_apply,he,Scheme.Hom.comp_apply]
    exact avoid_mark (D₀).old.prestable.projection s _ hs
      ((D₀).old.prestable.section_eq t) z hn w
  apply hp
  rw [h,Scheme.Hom.comp_apply]
  exact Sheet.mark_regular (G) _ _

theorem section_smooth_ne (hx : x ∈ (Q i).coordinates.domain) (t : Fin n)
    (hs : Smooth ((Q).curve i x).prestable.projection) : (forget hr).density i t x ≠ 0 := by
  let B := (forget hr).fixed i hx (𝟙 _)
  let _ : IsIso B.c := Tail.keep_iso B.A hr (Tail.drop hr B.A) B.x hs
  let _ : IsIso B.contract := by unfold Lift.contract; infer_instance
  intro he
  have ht := (B.point_eq_iff t).mpr (((forget hr).zero_iff hr i t hx).mp he)
  have h : B.source.prestable.marks 0 = B.source.prestable.marks t.succ :=
    (cancel_mono B.contract).mp (ht.trans (B.marks t).symm)
  exact Fin.succ_ne_zero t (Orders.marks_injective (C := B.source) h.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop
