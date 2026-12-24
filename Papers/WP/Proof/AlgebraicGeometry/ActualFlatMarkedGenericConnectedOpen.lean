import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualFlatMarkedTwoOpenConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteModuleGenericFree
import Papers.WP.Proof.AlgebraicGeometry.ActualGroundModuleTwoOpenCechCokernelBaseChange

/-! A proper chart comparison with finite first cokernel can be shrunk to
an original principal open with connected field fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.Geometry.GroundSections
open TensorProduct
open scoped TensorProduct nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev O (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev F {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) := (affineGroundModuleSheafFunctor q).obj (O X)

private abbrev C {R : Type} [CommRing R] {X : Scheme.{0}}
    (q : X ⟶ Spec (CommRingCat.of R)) (U : Bool → X.Opens) :=
  (F q).obj.obj (op (U false ⊓ U true)) ⧸ (actualTwoOpenDifference (F q) U).range

private abbrev scalar (R K : Type) [CommRing R] [CommRing K] [Algebra R K] :=
  Spec.map (CommRingCat.ofHom (algebraMap R K))

private theorem structureModule_quasicoherent (X : Scheme.{0}) : (O X).IsQuasicoherent := by
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ O X :=
    coproductUniqueIso (fun _ : PUnit ↦ O X)
  exact (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance

private theorem awayScalar_injective {R L : Type} [CommRing R] [IsDomain R] [Field L] [Algebra R L]
    (u : Function.Injective (algebraMap R L)) (a : R)
    (φ : Localization.Away a →+* L)
    (hφ : ∀ r : R, φ (algebraMap R (Localization.Away a) r) = algebraMap R L r) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a x
  have hp := congrArg φ hr
  rw [map_mul, hx, zero_mul, hφ] at hp
  have hr0 : r = 0 := u (hp.symm.trans (map_zero _).symm)
  rw [hr0, map_zero] at hr
  exact (IsUnit.mul_left_eq_zero
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away a) a |>.pow n)).mp hr

set_option maxHeartbeats 1800000 in
-- Restrict the literal quotient and the actual marking over the same principal base open.
/-- If a flat marked two-open model over a Noetherian domain has only
constants after an injective field change, and the actual first cokernel
is finite, some genuine principal open has connected field fibres. -/
theorem exists_actualFlatMarkedTwoOpenGeneric_connected
    {R L : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Field L] [Algebra R L]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of R)) [Flat q]
    (m : Spec (CommRingCat.of R) ⟶ X) (hm : m ≫ q = 𝟙 _)
    (U : Bool → X.Opens) (hU : iSup U = ⊤) (hAff : ∀ i, IsAffineOpen (U i))
    (hW : IsAffineOpen (U false ⊓ U true)) [Module.Finite R (C q U)]
    (hRL : Function.Injective (algebraMap R L))
    (hC : Function.Surjective (constants (pullback.snd q (scalar R L)))) :
    ∃ (a : R), a ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra (Localization.Away a) K],
        let w := scalar (Localization.Away a) K ≫ scalar R (Localization.Away a)
        ConnectedSpace ↥(pullback q w) ∧ Function.Bijective (constants (pullback.snd q w)) := by
  obtain ⟨a, ha, hFree⟩ := exists_actualFiniteModule_genericFree R (C q U)
  let A := Localization.Away a
  let u := scalar R A
  let X' := pullback q u
  let q' := pullback.snd q u
  let i := pullback.fst q u
  let : Flat q' := inferInstanceAs (Flat (pullback.snd q u))
  let : IsAffineHom u :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap R A))))
  let : IsAffineHom i := MorphismProperty.pullback_fst q u (inferInstanceAs (IsAffineHom u))
  let V (s : Bool) := i ⁻¹ᵁ U s
  have hTop : iSup V = ⊤ := i.iSup_preimage_eq_top hU
  have hVaff (s : Bool) : IsAffineOpen (V s) := (hAff s).preimage i
  have hInter : IsAffineOpen (V false ⊓ V true) := by
    rw [show V false ⊓ V true = i ⁻¹ᵁ (U false ⊓ U true) from i.preimage_inf.symm]
    exact hW.preimage i
  let : (O X).IsQuasicoherent := structureModule_quasicoherent X
  let : (O X').IsQuasicoherent := structureModule_quasicoherent X'
  let e := WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso i
  let E := actualGroundPullbackTwoOpenCokernelEquiv (IsPullback.of_hasPullback q u) (O X) (O X')
    e.hom U hAff hW
  let : Module.Free A (A ⊗[R] C q U) := hFree
  let : Module.Projective A (C q' V) := Module.Projective.of_equiv E
  let m' : Spec (CommRingCat.of A) ⟶ X' :=
    pullback.lift (u ≫ m) (𝟙 _) (by simp [Category.assoc, hm])
  have hm' : m' ≫ q' = 𝟙 _ := pullback.lift_snd _ _ _
  have hUnit : IsUnit (algebraMap R L a) := isUnit_iff_ne_zero.mpr fun e' =>
    ha (hRL (e'.trans (map_zero _).symm))
  let φ : A →+* L := IsLocalization.Away.lift a hUnit
  let : Algebra A L := φ.toAlgebra
  have hφ (r : R) : φ (algebraMap R A r) = algebraMap R L r := IsLocalization.Away.lift_eq a hUnit r
  let j := scalar A L
  let l := scalar R L
  have hj : j ≫ u = l := by
    rw [← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact hφ
  let J := pullback.lift (pullback.fst q l) (pullback.snd q l ≫ j) (by
    rw [Category.assoc, hj, pullback.condition])
  have hJ₁ : J ≫ i = pullback.fst q l := pullback.lift_fst _ _ _
  have hJ₂ : J ≫ q' = pullback.snd q l ≫ j := pullback.lift_snd _ _ _
  have H : IsPullback J (pullback.snd q l) q' j := by
    have H₀ : IsPullback (J ≫ i) (pullback.snd q l) q (j ≫ u) := by
      rw [hJ₁, hj]
      exact IsPullback.of_hasPullback q l
    exact H₀.of_right hJ₂ (IsPullback.of_hasPullback q u)
  have hNew : Function.Bijective (constants q') :=
    actualFlatMarkedFamily_constants_bijective_of_scalar H (awayScalar_injective hRL a φ hφ)
      m' hm' hC
  refine ⟨a, ha, ?_⟩
  intro K _ _
  let w := scalar A K
  let p := pullback.snd q' w
  let G := actualFlatMarkedTwoOpenFieldFibre_connected (IsPullback.of_hasPullback q' w)
    m' hm' V hTop hVaff hInter hNew
  let P := (IsPullback.of_hasPullback q' w).paste_horiz (IsPullback.of_hasPullback q u)
  let e₂ := P.isoPullback
  have hE : e₂.hom ≫ pullback.snd q (w ≫ u) = p := P.isoPullback_hom_snd
  refine ⟨e₂.hom.homeomorph.connectedSpace_iff.mp G.1, ?_⟩
  have hEq : constants (pullback.snd q (w ≫ u)) ≫ e₂.hom.appTop = constants p := by
    rw [constants, Category.assoc, ← Scheme.Hom.comp_appTop, hE]
    rfl
  have hBij : Function.Bijective (constants (pullback.snd q (w ≫ u)) ≫ e₂.hom.appTop) :=
    hEq.symm ▸ G.2
  constructor
  · intro x y h
    exact hBij.injective (congrArg e₂.hom.appTop h)
  · intro x
    obtain ⟨y, hy⟩ := hBij.surjective (e₂.hom.appTop x)
    exact ⟨y, (ConcreteCategory.bijective_of_isIso e₂.hom.appTop).injective hy⟩

end WP.AlgebraicGeometry.MarkedCurves
