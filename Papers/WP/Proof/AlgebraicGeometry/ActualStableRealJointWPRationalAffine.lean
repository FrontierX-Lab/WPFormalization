import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalFrame

/-! The actual polynomial evaluations are analytic and give a two-sided coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


theorem ev_analytic (x : Model 1) : AnalyticPoints (fun z : Model 1 => ev (z 0)) x := by
  apply Filter.Eventually.of_forall
  intro y r
  simp only [complexPointEval, ev, Scheme.ΓSpecIso_naturality]
  let p : Polynomial ℂ := (Scheme.ΓSpecIso A).hom.hom r
  change AnalyticAt ℂ (fun z : Model 1 => Polynomial.aeval (z 0) p) y
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial i a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X]
    exact analyticAt_const.mul
      (((ContinuousLinearMap.proj 0 : Model 1 →L[ℂ] ℂ).analyticAt y).pow _)

def value (t : Point (Spec A)) : ℂ := (Spec.preimage t).hom Polynomial.X

theorem value_ev (z : ℂ) : value (ev z) = z := by
  rw [value, ev, Spec.preimage_map]
  exact Polynomial.aeval_X _

theorem ev_value (t : Point (Spec A))
    (h : t ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))) = 𝟙 _) :
    ev (value t) = t := by
  have e := congrArg Spec.preimage h
  rw [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at e
  suffices eq : CommRingCat.ofHom (Polynomial.aeval (value t)).toRingHom = Spec.preimage t by
    rw [ev, eq, Spec.map_preimage]
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext'
  · apply RingHom.ext
    intro a
    exact (Polynomial.aeval_C _ a).trans (ConcreteCategory.congr_hom e a).symm
  · exact Polynomial.aeval_X _

theorem value_analytic {a : Model 1 → Point (Spec A)} {x : Model 1}
    (h : AnalyticPoints a x) : AnalyticAt ℂ (fun z => value (a z)) x := by
  have he (w : Point (Spec A)) :
      value w = complexPointEval w ((Scheme.ΓSpecIso A).inv.hom Polynomial.X) := by
    have e := Scheme.ΓSpecIso_inv_naturality (Spec.preimage w)
    rw [Spec.map_preimage] at e
    have e' : (Scheme.ΓSpecIso A).inv ≫
        w.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom = Spec.preimage w := by
      rw [← Category.assoc, ← e, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (ConcreteCategory.congr_hom e' Polynomial.X).symm
  simp only [he]
  exact (show RegularNear _ x from h).self_of_nhds _

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
