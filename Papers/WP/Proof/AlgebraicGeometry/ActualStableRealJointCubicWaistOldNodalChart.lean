import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistOldNodalJet

/-! A vertical direction vanishing in total-space coordinates gives a constant jet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver Position

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {j : Index Y}
    {e : ℕ} {U : Scheme.{0}} [IsAffine U] {a : Model e} {v : Model e → Point U}

local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))

variable {J : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {c : Point (P.family j).family.prestable.curve → Model d × ℂ}
    {b : Model d × ℂ}

theorem System.jet_constant (h : System.FamilyGerm (P := P) (j := j) J c b)
    (u : U ⟶ T) (hv : AnalyticPoints v a) {f : Model e → Model d × ℂ}
    (hf : AnalyticAt ℂ f a) (he : f a = b) (hi : ∀ᶠ z in 𝓝 a, J (f z) = v z ≫ u)
    (z : Model e) (hz : fderiv ℂ f a z = 0) :
    Jet.point hv z ≫ u = Jet.base ≫ v a ≫ u := by
  subst b
  obtain ⟨_,_,W,hW,w,hw,B,p,_,hp,_,hc⟩ := h
  have ht := hf.continuousAt.eventually hc
  have hm : ∀ᶠ y in 𝓝 a, v y ≫ u = B.point ((p ∘ f) y) ≫ w :=
    (hi.and ht).mono fun _ hy => hy.1.symm.trans hy.2.2.symm
  have hh := Jet.push_open u w hv (B.analytic _ hc.self_of_nhds.1)
    (hp.comp hf).differentiableAt hm z
  rw [fderiv_comp _ hp.differentiableAt hf.differentiableAt,ContinuousLinearMap.comp_apply,
    hz,map_zero,Jet.point_zero,Category.assoc,← hm.self_of_nhds] at hh
  exact hh

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget.Fibre
