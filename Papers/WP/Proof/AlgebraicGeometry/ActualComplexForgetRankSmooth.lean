import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcRank
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRankSource
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRealVerticalTangent

/-! Rank of the actual forgetful map above every smooth target curve. -/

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

variable {P : Pieces Y d} {Q : Pieces Z e}
    (hr : 2 < 2 * g + n) (F : Projection (stableSystem hr) Q P)

theorem rank_smooth (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {z : Model e} (hz : z ∈ (Q i).coordinates.domain)
    (h : Smooth (P.curve (F.onIndex i) (F.onChart i z)).prestable.projection) :
    Function.Surjective (fderiv ℂ (F.onChart i) z) := by
  by_cases hc : ∃ t, collides (stableSystem hr) Q i t z
  · obtain ⟨t,ht⟩ := hc
    exact Fibre.Arc.collision_rank hr F hZ (P.pairs hY hr) i hz t ht
  let C := P.curve (F.onIndex i) (F.onChart i z)
  let B := F.fixed i hz (𝟙 C)
  have hu : ∀ t, B.point ≠ C.prestable.marks t :=
    fun t he => hc ⟨t,(B.point_eq_iff t).mp he⟩
  let _ := B.unchanged hu
  apply F.complex_rank_source hr hY hZ i hz
  change Smooth B.source.prestable.projection
  rw [← B.over_base]
  infer_instance

theorem rank_smooth_real (hY : chartAtlas Y) (hZ : chartAtlas Z)
    (i : Index Z) {x : RealModel e} (hx : complexify e x ∈ (Q i).coordinates.domain)
    (h : Smooth (P.curve (F.onIndex i) (F.onChart i (complexify e x))).prestable.projection) :
    Function.Surjective (fderiv ℝ (F.chartMap i) x) := by
  have hs := F.rank_smooth hr hY hZ i hx h
  have ha := ((F.analytic i _ hx).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp x
    (complexify e).hasFDerivAt
  have hb := (complexify d).symm.hasFDerivAt.comp x ha
  rw [chartMap,hb.fderiv]
  intro v
  obtain ⟨w,hw⟩ := hs (complexify d v)
  refine ⟨(complexify e).symm w,?_⟩
  change (complexify d).symm (fderiv ℂ (F.onChart i) (complexify e x)
    (complexify e ((complexify e).symm w))) = v
  rw [ContinuousLinearEquiv.apply_symm_apply,hw,ContinuousLinearEquiv.symm_apply_apply]

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
