import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchTotalChart

/-! Read the moving point in total-space coordinates along the central closed disk. -/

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

theorem read_family (hz : z ∈ closedBall (0 : ℂ) D.disk.r) (hw : w ∈ A.domain)
    (hv : D.familyPoint R hx he hY hZ (x, z) = A.point w ≫ u) :
    ∃ f : Model d × ℂ → Model (d + 1), AnalyticAt ℂ f (x,z) ∧ f (x,z) = w ∧
      ∀ᶠ p in 𝓝 (x,z), f p ∈ A.domain ∧ A.point (f p) ≫ u = D.familyPoint R hx he hY hZ p := by
  obtain ⟨b,hb,hb'⟩ := D.family_lift R hx he hY hZ hz u _ hv
  have hg : ∀ᶠ p in 𝓝 (x,z),
      b p ≫ u ≫ (P.family j).family.prestable.projection ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hb',D.family_base R hx he hY hZ hz,
      (continuous_fst.tendsto (x,z)).eventually ((P j).coordinates.isOpen.eventually_mem hx)]
      with p hp hp' ht
    rw [← Category.assoc,hp,← Category.assoc,hp']
    exact (P j).coordinates.ground_eq ht
  have hb₀ : b (x, z) = A.point w := (cancel_mono u).mp (hb'.self_of_nhds.trans hv)
  refine ⟨A.read ∘ b,A.read_analytic hb,?_,?_⟩
  · rw [Function.comp_apply,hb₀,A.read_point hw]
  filter_upwards [A.recovers hb hg hw hb₀,hb'] with p hp ht
  exact ⟨hp.1,(congrArg (· ≫ u) hp.2.symm).trans ht⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
