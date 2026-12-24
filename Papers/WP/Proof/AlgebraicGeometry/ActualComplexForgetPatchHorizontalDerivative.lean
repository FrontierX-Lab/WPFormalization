import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskEmbeddedDerivative

/-! The base chart reads off the first component of each tangent vector. -/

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

omit [IsAffine U] [IsOpenImmersion u] in
theorem first_component (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ l : Model (d + 1) →L[ℂ] Model d, ∀ v, l (fderiv ℂ f (x,z) v) = v.1 := by
  let m := (P.family j).family.prestable.projection
  let a := fun t => A.point t ≫ u ≫ m
  let b := (P j).coordinates.read ∘ a
  have ha : AnalyticPoints a (f (x,z)) := (A.analytic _ hg.self_of_nhds.1).comp _
  have hb : AnalyticAt ℂ b (f (x,z)) := (P j).coordinates.read_analytic ha
  have he : b ∘ f =ᶠ[𝓝 (x,z)] Prod.fst := by
    filter_upwards [hg,D.family_base R hx he hY hZ hz,
      (continuous_fst.tendsto (x,z)).eventually ((P j).coordinates.isOpen.eventually_mem hx)]
      with p hp hp' ht
    change (P j).coordinates.read (A.point (f p) ≫ u ≫ m) = p.1
    rw [← Category.assoc,hp.2,show m = (P.family j).family.prestable.projection from rfl,
      hp',(P j).coordinates.read_point ht]
  have hr := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hb.differentiableAt hf.differentiableAt,fderiv_fst] at hr
  exact ⟨fderiv ℂ b (f (x,z)),fun v => DFunLike.congr_fun hr v⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
