import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetMarkFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFiniteCentres

/-! Choose a smooth affine base chart before constructing the moving quotients. -/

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

open SmoothingDensity
local notation:max "pt " B:max => Spec (CommRingCat.of B)

variable {j : Index Y} {x : Model d}

theorem smooth_affine_base (hx : x ∈ (P j).coordinates.domain)
    [Smooth (P.curve j x).prestable.projection] :
    ∃ (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base)
      (_ : IsOpenImmersion p) (s : Model d → Point (pt B)),
      Smooth (cartesianStableFamily (P.family j).family p).prestable.projection ∧
      AnalyticPoints s x ∧ ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y := by
  let _ := (P j).affine
  let C := (P j).coordinates
  let H := (P.family j).family
  let U := good H
  have h : C.point x (IsLocalRing.closedPoint ℂ) ∈ U :=
    Submersion.good_of_smooth H (C.point x) inferInstance
  obtain ⟨W,hW,hw,hl⟩ := exists_isAffineOpen_mem_and_subset h
  let p := hW.fromSpec
  obtain ⟨t,ht⟩ := lift_affine_open (s := C.point x) hW hw
  obtain ⟨s,hs⟩ := affine_lift p (C.analytic _ hx) ht
  refine ⟨Γ((P.family j).base,W),inferInstance,p,inferInstance,s,?_,hs.analytic,hs.projects⟩
  have hm : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι, hW.range_fromSpec]
    exact hl
  let u := IsOpenImmersion.lift U.ι p hm
  let a := (Tail.stage H U.ι u p (IsOpenImmersion.lift_fac _ _ hm)).inv
  let _ := good_smooth H
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd (cartesianStableFamily H U.ι).prestable.projection u)
  infer_instance

end System
end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
