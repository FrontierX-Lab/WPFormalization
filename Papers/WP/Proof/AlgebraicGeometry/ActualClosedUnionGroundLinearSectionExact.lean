import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionAffineSectionExact
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionScalarChange

/-! The original affine closed-union sequence is linear over the original
affine ground, with the usual structure sheaf action at each section. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [CommRing K] {X Y : Scheme.{0}}

private abbrev Sec (q : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) :=
  (affineGroundStructureModuleSheaf q).obj.obj (op U)

private def appLELinear (q : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ Spec (CommRingCat.of K))
    (f : Y ⟶ X) (hOver : f ≫ q = p)
    (U : X.Opens) (V : Y.Opens) (h : V ≤ f ⁻¹ᵁ U) : Sec q U →ₗ[K] Sec p V where
  __ := (f.appLE U V h).hom.toAddMonoidHom
  map_smul' k a := by
    have hConst : affineGroundConstants q U ≫ f.appLE U V h = affineGroundConstants p V := by
      simp only [affineGroundConstants, Category.assoc, Scheme.Hom.appLE_comp_appLE, hOver]
    let a₀ : Γ(X, U) := a
    change (f.appLE U V h) ((affineGroundConstants q U) k * a₀) =
        (affineGroundConstants p V) k * (f.appLE U V h) a₀
    rw [map_mul]
    exact congrArg (· * (f.appLE U V h) a₀) (ConcreteCategory.congr_hom hConst k)

variable (q : X ⟶ Spec (CommRingCat.of K)) (I J : X.IdealSheafData) (U : X.Opens)

private abbrev Part (I : X.IdealSheafData) := Sec (I.subschemeι ≫ q) (I.subschemeι ⁻¹ᵁ U)

/-- The original structure sections on an open restrict linearly over the
original ground to the two closed parts. -/
def actualClosedUnionSectionPairLinear : Sec q U →ₗ[K] (Part q U I × Part q U J) :=
  (appLELinear q _ I.subschemeι rfl U _ le_rfl).prod (appLELinear q _ J.subschemeι rfl U _ le_rfl)

private def inclusionLinear {I J : X.IdealSheafData} (h : I ≤ J) :
    Part q U I →ₗ[K] Part q U J :=
  appLELinear (I.subschemeι ≫ q) (J.subschemeι ≫ q) (inclusion h)
    (by rw [← Category.assoc, inclusion_subschemeι])
    (I.subschemeι ⁻¹ᵁ U) (J.subschemeι ⁻¹ᵁ U)
    (by rw [← Scheme.Hom.comp_preimage, inclusion_subschemeι])

/-- The original difference of sections on the schematic intersection
also respects the original affine ground action. -/
def actualClosedUnionSectionDifferenceLinear :
    (Part q U I × Part q U J) →ₗ[K] Part q U (I ⊔ J) :=
  (inclusionLinear q U (le_sup_left : I ≤ I ⊔ J)).comp (LinearMap.fst K _ _) -
    (inclusionLinear q U (le_sup_right : J ≤ I ⊔ J)).comp (LinearMap.snd K _ _)

private theorem sectionPair_coe (x : Sec q U) :
    actualClosedUnionSectionPairLinear q I J U x = actualClosedUnionSectionPair I J U x := by
  change ((I.subschemeι.appLE U (I.subschemeι ⁻¹ᵁ U) le_rfl) x,
    (J.subschemeι.appLE U (J.subschemeι ⁻¹ᵁ U) le_rfl) x) = _
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app]
  rfl

private theorem inclusionLinear_coe {I J : X.IdealSheafData} (h : I ≤ J) (x : Part q U I) :
    inclusionLinear q U h x = idealSheafClosedInclusion_app h U x := rfl

private theorem sectionDifference_coe (x : Part q U I × Part q U J) :
    actualClosedUnionSectionDifferenceLinear q I J U x =
      actualClosedUnionSectionDifference I J U x := by
  change inclusionLinear q U (le_sup_left : I ≤ I ⊔ J) x.1 -
    inclusionLinear q U (le_sup_right : J ≤ I ⊔ J) x.2 = _
  rw [inclusionLinear_coe, inclusionLinear_coe]
  rfl

/-- The affine Mayer–Vietoris section sequence is short exact with the
actual original ground-linear structures. -/
theorem actualClosedUnionAffineGroundSection_shortExact (hIJ : I ⊓ J = ⊥) (hU : IsAffineOpen U) :
    Function.Injective (actualClosedUnionSectionPairLinear q I J U) ∧
      Function.Exact (actualClosedUnionSectionPairLinear q I J U)
        (actualClosedUnionSectionDifferenceLinear q I J U) ∧
      Function.Surjective (actualClosedUnionSectionDifferenceLinear q I J U) := by
  have hPair : ⇑(actualClosedUnionSectionPairLinear q I J U) =
      ⇑(actualClosedUnionSectionPair I J U) := funext (sectionPair_coe q I J U)
  have hDiff : ⇑(actualClosedUnionSectionDifferenceLinear q I J U) =
      ⇑(actualClosedUnionSectionDifference I J U) := funext (sectionDifference_coe q I J U)
  rw [hPair, hDiff]
  exact actualClosedUnionAffineSection_shortExact I J U hIJ hU

/-- The actual structure module of an original closed subscheme, pushed
forward to the original ambient scheme along its closed immersion. -/
abbrev actualClosedPartGroundStructureSheaf (I : X.IdealSheafData) :=
  (TopCat.Sheaf.pushforward (ModuleCat K) I.subschemeι.base).obj
    (affineGroundStructureModuleSheaf (I.subschemeι ≫ q))

/-- Actual restriction of the original ground-structure sheaf to the
given closed subscheme, viewed on the same ambient scheme. -/
def actualClosedPartGroundStructureRestriction (I : X.IdealSheafData) :
    affineGroundStructureModuleSheaf q ⟶ actualClosedPartGroundStructureSheaf q I where
  hom := {
    app V := by
      change Sec q V.unop ⟶ Part q V.unop I
      exact ConcreteCategory.ofHom (C := ModuleCat K) (X := Sec q V.unop)
        (Y := Part q V.unop I) (appLELinear q _ I.subschemeι rfl V.unop _ le_rfl)
    naturality := by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro x
      let j := I.subschemeι
      have e : X.presheaf.map f ≫ j.appLE W.unop (j ⁻¹ᵁ W.unop) le_rfl =
          j.appLE V.unop (j ⁻¹ᵁ V.unop) le_rfl ≫
            I.subscheme.presheaf.map ((Opens.map j.base).map f.unop).op := by
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ConcreteCategory.congr_hom e x }

/-- Actual restriction between two closed subschemes on the same
ambient scheme, with the original ground action in each section. -/
def actualClosedPartGroundStructureInclusion {I J : X.IdealSheafData} (h : I ≤ J) :
    actualClosedPartGroundStructureSheaf q I ⟶ actualClosedPartGroundStructureSheaf q J where
  hom := {
    app V := by
      change Part q V.unop I ⟶ Part q V.unop J
      exact ConcreteCategory.ofHom (C := ModuleCat K) (X := Part q V.unop I)
        (Y := Part q V.unop J) (inclusionLinear q V.unop h)
    naturality := by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro x
      let a := (Opens.map I.subschemeι.base).map f.unop
      let b := (Opens.map J.subschemeι.base).map f.unop
      have e : I.subscheme.presheaf.map a.op ≫ idealSheafClosedInclusion_app h W.unop =
          idealSheafClosedInclusion_app h V.unop ≫ J.subscheme.presheaf.map b.op := by
        unfold idealSheafClosedInclusion_app
        rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]
      exact ConcreteCategory.congr_hom e x }

@[simp] theorem actualClosedPartGroundStructureRestriction_app (I : X.IdealSheafData)
    (U : X.Opens) (x : Sec q U) :
    (actualClosedPartGroundStructureRestriction q I).hom.app (op U) x = I.subschemeι.app U x := by
  change I.subschemeι.appLE U (I.subschemeι ⁻¹ᵁ U) le_rfl x = _
  rw [Scheme.Hom.appLE_eq_app]

@[simp] theorem actualClosedPartGroundStructureInclusion_app {I J : X.IdealSheafData} (h : I ≤ J)
    (U : X.Opens) (x : Part q U I) :
    (actualClosedPartGroundStructureInclusion q h).hom.app (op U) x =
      idealSheafClosedInclusion_app h U x := by
  change inclusionLinear q U h x = _
  exact inclusionLinear_coe q U h x

end WP.AlgebraicGeometry.MarkedCurves
