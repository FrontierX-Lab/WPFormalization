import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedPair
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchSeparation

/-! Distinct origins of different disks stay distinct in all sufficiently close fibres. -/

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


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ



local notation "H₀" => familyPoint D R hx he hY hZ

local notation "S₀" => sheet D R hx he hY hZ

variable (E : Patch F (P.curve j x))
local notation "H₁" => familyPoint E R hx he hY hZ

theorem separate_pair (hne : D.disk.point 0 ≠ E.disk.point 0) :
    ∀ᶠ y in 𝓝 ((x, (0 : ℂ)),(x, (0 : ℂ))), (H₀) y.1 ≠ (H₁) y.2 := by
  have hz := mem_closedBall_self (x := (0 : ℂ)) D.disk.pos.le
  have ht := mem_closedBall_self (x := (0 : ℂ)) E.disk.pos.le
  let _ := (R (F.onIndex D.i) j).affine
  let _ := (P (F.onIndex D.i)).affine
  let _ := (R (F.onIndex E.i) j).affine
  let _ := (P (F.onIndex E.i)).affine
  let _ := (P j).affine
  let _ := (P.family j).family.prestable.proper
  apply le_principal_iff.mp
  apply le_iff_ultrafilter.mpr
  intro l hl
  apply le_principal_iff.mpr
  by_contra hn
  have hh := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  have ha := (continuous_fst.tendsto ((x, (0 : ℂ)),(x, (0 : ℂ)))).mono_left hl
  have hb := (continuous_snd.tendsto ((x, (0 : ℂ)),(x, (0 : ℂ)))).mono_left hl
  have h : (H₀) (x, 0) = (H₁) (x, 0) :=
    separated_pair_limit (P.family j).family.prestable.projection (D.place R) (E.place R)
      (D.route_limit R hx he hY hZ hz ha) (E.route_limit R hx he hY hZ ht hb)
      (hh.mono fun _ he' => not_not.mp he')
  rw [D.family_at R hx he hY hZ hz,E.family_at R hx he hY hZ ht] at h
  apply hne
  apply pullback.hom_ext h
  exact (D.disk.ground_eq hz).trans (E.disk.ground_eq ht).symm
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
