import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionSingle

/-! The target remains smooth on a neighborhood in its complex chart. -/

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

open SmoothingDensity

theorem smooth_near {j : Index Y} {x : Model d} (hx : x ∈ (P j).coordinates.domain)
    (hs : Smooth (P.curve j x).prestable.projection) :
    ∀ᶠ y in 𝓝 x, y ∈ (P j).coordinates.domain ∧ Smooth (P.curve j y).prestable.projection := by
  let C := (P j).coordinates
  let F := (P.family j).family
  let U := good F
  let _ := (P j).affine
  let z := C.point x
  have hm : Set.range z ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    rw [Subsingleton.elim t (IsLocalRing.closedPoint ℂ)]
    exact Submersion.good_of_smooth F z hs
  let y := IsOpenImmersion.lift U.ι z hm
  have hy : z ≫ 𝟙 _ = y ≫ U.ι ≫ 𝟙 _ := by
    rw [Category.comp_id,Category.comp_id,IsOpenImmersion.lift_fac]
  obtain ⟨T,_,l,r,b,hl,_,hb⟩ := Position.immersed_lift (𝟙 _) (𝟙 _) U.ι
    (C.analytic _ hx) (Eventually.of_forall fun w => ⟨C.point w,rfl⟩) y hy
  rw [Category.comp_id,Category.comp_id] at hl
  filter_upwards [hb,C.isOpen.eventually_mem hx] with w hw hw'
  refine ⟨hw',?_⟩
  have he : (b w ≫ r) ≫ U.ι = C.point w := by
    rw [Category.assoc,← hl,hw]
  let a := (Tail.stage F U.ι _ _ he).inv
  let _ := good_smooth F
  change Smooth (cartesianStableFamily F (C.point w)).prestable.projection
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd (cartesianStableFamily F U.ι).prestable.projection _)
  infer_instance
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
