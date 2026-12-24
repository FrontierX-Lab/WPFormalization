import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSpherePoint

/-! Each remaining label has an analytic affine reading in the three-point frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n)

namespace Sphere


theorem finite_mark (C : StableMarkedCurveFamily G₀ 0 n) [Smooth C.prestable.projection]
    (j : Fin n) (hj : j ≠ three hr 2) :
    ∃ z, C.prestable.marks j ≫ (frame hr C).iso.hom = ev z ≫ linePolynomialChart ℂ false := by
  rcases cover hr C (marked hr j) with ⟨z, hz⟩ | hz
  · exact ⟨z, (mark_value hr C j z).mpr hz⟩
  rw [loc_infty] at hz
  have he : C.prestable.marks j = C.prestable.marks (three hr 2) :=
    congrArg Surface.point hz
  let t := IsLocalRing.closedPoint ℂ
  exact (Set.disjoint_left.mp (C.prestable.disjoint hj) (Set.mem_range_self t)
    ⟨t, congrArg (fun s : G₀ ⟶ C.prestable.curve => s t) he.symm⟩).elim

variable {d : ℕ}

theorem value_near {a : Model d → Point (Spec A)} {x : Model d}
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

theorem affine_mark {W : Scheme.{0}} [IsAffine W] (a : W ⟶ projectiveLine ℂ)
    {b : Model d → Point W} {x : Model d} (hb : AnalyticPoints b x)
    (z : ℂ) (hz : b x ≫ a = ev z ≫ linePolynomialChart ℂ false)
    (hg : ∀ᶠ y in 𝓝 x, (b y ≫ a) ≫ lineStructureMorphism ℂ = 𝟙 _) :
    ∃ f : Model d → ℂ, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x,
      b y ≫ a = ev (f y) ≫ linePolynomialChart ℂ false := by
  obtain ⟨V, hV, l, r, w, hl, hw, hw'⟩ := Position.immersed_lift a (𝟙 _)
    (linePolynomialChart ℂ false) hb (Eventually.of_forall fun _ => ⟨_, (Category.comp_id _).symm⟩)
    (ev z) (by rw [Category.comp_id, hz])
  rw [Category.comp_id] at hl
  let g := fun y => w y ≫ r
  have ha : AnalyticPoints g x := hw.comp r
  refine ⟨fun y => value (g y), value_near ha, ?_⟩
  filter_upwards [hw', hg] with y hy hp
  have he : b y ≫ a = g y ≫ linePolynomialChart ℂ false := by
    rw [← hy, Category.assoc, hl, ← Category.assoc]
  rw [he] at hp
  rw [Category.assoc, linePolynomialChart_ground] at hp
  rwa [ev_value (g y) hp]

end Sphere

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
