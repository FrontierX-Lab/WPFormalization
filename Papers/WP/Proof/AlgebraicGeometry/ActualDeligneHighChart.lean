import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneAffineCorrection
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleCoordinateChart

/-! A common étale neighbourhood for the higher graded pieces, including
the actual complex lift in the source coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.MarkedCurves.ArbitraryLogarithmic

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {R : Type} [CommRing R] {a b d g k m n r s t l : ℕ}
    {F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n}

open ComplexEtale Filter

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {S : Scheme.{0}} {G : StableMarkedCurveFamily S g n}

theorem high_chart [IsAffine S] (G : StableMarkedCurveFamily S g n)
    (π : S ⟶ pt ℂ) (hr : 2 < 2 * g + n) (x : Point S) :
    ∃ (R : Type) (_ : CommRing R) (p : pt R ⟶ S) (_ : IsOpenImmersion p)
      (z : Point (pt R)), z ≫ p = x ∧ Nonempty (High (cartesianStableFamily G p)) := by
  let U := S.isoSpec.inv
  let _ : Algebra ℂ Γ(S, ⊤) := (Spec.preimage (U ≫ π)).hom.toAlgebra
  obtain ⟨a,s,w,h,⟨b⟩⟩ := high_near (R := Γ(S, ⊤)) (cartesianStableFamily G U) hr
    (x ≫ S.isoSpec.hom)
  let p := Spec.algebraMap Γ(S, ⊤) (Localization.Away a)
  let q := Spec.algebraMap (Localization.Away a) (Localization.Away s)
  let _ : IsOpenImmersion p :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of Γ(S, ⊤)) a
  let _ : IsOpenImmersion q :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (Localization.Away a)) s
  let e := (cartesianStableFamilyComposition U (q ≫ p)).app G
  refine ⟨Localization.Away s,inferInstance,(q ≫ p) ≫ U,inferInstance,w,?_,
    ⟨⟨_,_,_,b.five.move e,b.six.move e,b.eight.move e⟩⟩⟩
  rw [← Category.assoc, h]
  simp [U]

theorem point_surj (z : Point (pt R)) (π : pt R ⟶ pt ℂ) (h : z ≫ π = 𝟙 _) :
    Function.Surjective (Spec.preimage z).hom := by
  intro c
  have he := Spec.preimage_comp z π
  rw [h, Spec.preimage_id] at he
  exact ⟨(Spec.preimage π).hom c, ConcreteCategory.congr_hom he.symm c⟩

theorem preimage_value (z : Point (pt R)) (c : R) :
    (Spec.preimage z).hom c =
      complexPointEval z ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c) := by
  have h := Scheme.ΓSpecIso_naturality (Spec.preimage z)
  rw [Spec.map_preimage] at h
  change (Spec.preimage z).hom c =
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
      z.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom c
  rw [h, Iso.inv_hom_id_assoc]

theorem analytic_preimage {z : Model d → Point (pt R)} {x : Model d}
    (h : AnalyticPoints z x) (c : R) : AnalyticAt ℂ (fun y => (Spec.preimage (z y)).hom c) x := by
  have e := funext fun y => preimage_value (R := R) (z y) c
  rw [e]
  exact (show RegularNear _ x from h).self_of_nhds
    ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom c)

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol
