import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchVerticalDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchHorizontalDerivative

/-! The moving position is a local analytic isomorphism. -/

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

variable {U : Scheme.{0}} [IsAffine U] (u : U ⟶ (P.family j).family.prestable.curve)
  [IsOpenImmersion u]
  (A : LocalChart (u ≫ (P.family j).family.prestable.projection ≫ (P.family j).ground) (d + 1))
  {w : Model (d + 1)} {z : ℂ}

variable {f : Model d × ℂ → Model (d + 1)} (hf : AnalyticAt ℂ f (x, z))
    (hg : ∀ᶠ p in 𝓝 (x, z), f p ∈ A.domain ∧ A.point (f p) ≫ u = D.familyPoint R hx he hY hZ p)

include hf hg

theorem invertible (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ p : OpenPartialHomeomorph (Model d × ℂ) (Model (d + 1)),
      ⇑p = f ∧ (x, z) ∈ p.source ∧ AnalyticAt ℂ p.symm (f (x,z)) := by
  let L := fderiv ℂ f (x,z)
  obtain ⟨l,hl⟩ := D.first_component R hx he hY hZ u A hf hg hz
  have hn : L (0,1) ≠ 0 := D.nonzero_axis R hx he hY hZ u A hf hg hz
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨s,t⟩ ht
    have hs : s = 0 := (hl (s,t)).symm.trans ((congrArg l ht).trans (map_zero _))
    subst s
    have h : (0,t) = t • ((0,1) : Model d × ℂ) := by simp
    rw [h,map_smul] at ht
    rw [(smul_eq_zero.mp ht).resolve_right hn]
    rfl
  have hd : Module.finrank ℂ (Model d × ℂ) = Module.finrank ℂ (Model (d + 1)) := by
    simp [Model,Module.finrank_prod]
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := L.toLinearMap)).mp hi
  let l := (LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv
  have ht : HasStrictFDerivAt f (l : Model d × ℂ →L[ℂ] Model (d + 1)) (x,z) :=
    hf.hasStrictFDerivAt
  let p := ht.toOpenPartialHomeomorph f
  have h₀ : (x, z) ∈ p.source := ht.mem_toOpenPartialHomeomorph_source
  exact ⟨p,rfl,h₀,p.analyticAt_symm' (i := l) h₀ hf rfl⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
