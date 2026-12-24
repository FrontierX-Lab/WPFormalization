import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedGap
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneMarkJets

/-! Compare a landed first jet with its expression in an affine open chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver Position

variable {e d : ℕ} {S T X : Scheme.{0}} [IsAffine S] [IsAffine T]
    {a : Model e → Point S} {b : Model d → Point T} {x : Model e} {g : Model e → Model d}

theorem Jet.push_open (u : S ⟶ X) (w : T ⟶ X) [IsOpenImmersion w]
    (ha : AnalyticPoints a x) (hb : AnalyticPoints b (g x))
    (hg : DifferentiableAt ℂ g x) (he : ∀ᶠ z in 𝓝 x, a z ≫ u = b (g z) ≫ w)
    (v : Model e) :
    Jet.point ha v ≫ u = Jet.point hb (fderiv ℂ g x v) ≫ w := by
  let z := pullback.lift (a x) (b (g x)) he.self_of_nhds
  let L := pullback.fst u w
  let R := pullback.snd u w
  obtain ⟨A,hA,ht,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := z (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨s,hs⟩ := lift_affine_open (s := z) hA ht
  let m := hA.fromSpec
  have hm : s ≫ m ≫ L = a x := by rw [← Category.assoc,hs,pullback.lift_fst]
  obtain ⟨p,hp⟩ := affine_lift (m ≫ L) ha hm
  have h : ∀ᶠ y in 𝓝 x, p y ≫ m ≫ R = b (g y) := by
    filter_upwards [hp.projects,he] with y hy hy'
    apply (cancel_mono w).mp
    rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc m,
      ← Category.assoc,hy,hy']
  rw [← Jet.point_comp hp.analytic ha (m ≫ L) hp.projects,
    ← Jet.push hp.analytic hb (m ≫ R) g hg rfl h,
    Category.assoc,Category.assoc,pullback.condition,Category.assoc,Category.assoc]

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
