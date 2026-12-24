import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal

/-! A genuine framed rational fibre imposes one actual linear
condition on the original global sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- If global functions are all constants, their actual field-linear
unit module sections have precisely the original one-dimensional space. -/
def actualGroundUnitGlobalSectionsEquivConstants
    {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    (h : Function.Bijective (WP.Geometry.GroundSections.constants q)) :
    K ≃ₗ[K] ((affineGroundModuleSheafFunctor q).obj (unit X)).obj.obj (op ⊤) := by
  let f := WP.Geometry.GroundSections.constants q
  let T := ((affineGroundModuleSheafFunctor q).obj (unit X)).obj.obj (op ⊤)
  have hf : f = affineGroundConstants q ⊤ := by
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ q.appLE ⊤ ⊤ _
    exact congrArg (fun w ↦ (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ w)
      (Scheme.Hom.appLE_eq_app q).symm
  refine LinearEquiv.ofBijective
    ({ toFun := fun k ↦ f k
       map_add' := map_add f.hom
       map_smul' := fun a b ↦ ?_ } : K →ₗ[K] T) h
  change f (a * b) = a • (show T from f b)
  rw [affineGroundModuleSheafFunctor_smul, map_mul]
  exact congrArg (fun z : CommRingCat.of K ⟶ Γ(X, ⊤) ↦ z a * f b) hf

set_option maxHeartbeats 1400000 in
-- Transport the actual common local frame and then the actual open pullback to the point.
/-- A genuine local frame containing a rational point induces an
actual rank-one frame on that point's own pullback module. -/
def actualLocalUnitFrame_rationalFibre
    {K : Type} [Field K] {X : Scheme.{0}} (M : X.Modules) (U : X.Opens)
    (e : M.restrict U.ι ≅ unit U.toScheme)
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p (IsLocalRing.closedPoint K) ∈ U) :
    (Scheme.Modules.pullback p).obj M ≅ unit (Spec (CommRingCat.of K)) := by
  have hpU : Set.range p ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact hp
  let v := IsOpenImmersion.lift U.ι p hpU
  have hv : v ≫ U.ι = p := IsOpenImmersion.lift_fac _ _ _
  let E := Scheme.Modules.restrictFunctorIsoPullback U.ι
  exact (Scheme.Modules.pullbackCongr hv.symm).app M ≪≫
    ((Scheme.Modules.pullbackComp v U.ι).app M).symm ≪≫
    (Scheme.Modules.pullback v).mapIso ((E.app M).symm ≪≫ e) ≪≫ unitPullbackIso v

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
-- The genuine fibre evaluation has one-dimensional target by the given original fibre frame.
/-- Two independent original global sections of a genuine framed line
ensure a nonzero section with zero pullback to the specified rational fibre. -/
theorem exists_actualFramedLine_nonzeroSection_zeroAtRationalPoint
    {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
    (M : X.Modules) (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ q = 𝟙 _)
    (e : (Scheme.Modules.pullback p).obj M ≅ unit (Spec (CommRingCat.of K)))
    (hG : 2 ≤ Module.finrank K (((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤))) :
    ∃ t : unit X ⟶ M, t ≠ 0 ∧ (Scheme.Modules.pullback p).map t = 0 := by
  let Z := Spec (CommRingCat.of K)
  let idZ : Z ⟶ Z := 𝟙 _
  let ΓM := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)
  let ΓZ := ((affineGroundModuleSheafFunctor idZ).obj (unit Z)).obj.obj (op ⊤)
  have hDiag : p ≫ q = idZ ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)) := by
    rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
    exact hp
  let f := actualGroundPullbackSection q idZ p hDiag M (unit Z) e.hom ⊤
  let g : ΓM →ₗ[K] ΓZ :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a b ↦ by
        change f (a • b) = a • f b
        rw [f.map_smulₛₗ, Algebra.algebraMap_self_apply] }
  have hBij : Function.Bijective (WP.Geometry.GroundSections.constants idZ) := by
    change Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫
      (𝟙 Z : Z ⟶ Z).appTop)
    rw [Scheme.Hom.id_appTop, Category.comp_id]
    exact (ConcreteCategory.bijective_of_isIso _)
  let e0 : K ≃ₗ[K] ΓZ := actualGroundUnitGlobalSectionsEquivConstants idZ hBij
  let _ : Module.Finite K ΓZ := Module.Finite.of_surjective e0.toLinearMap e0.surjective
  have hZ : Module.finrank K ΓZ = 1 := e0.finrank_eq.symm.trans (Module.finrank_self K)
  change 2 ≤ Module.finrank K ΓM at hG
  have hExists : ∃ a : ΓM, a ≠ 0 ∧ g a = 0 := by
    by_contra! h
    have hg : Function.Injective g := LinearMap.ker_eq_bot.mp
      ((Submodule.eq_bot_iff _).mpr fun a ha ↦ not_not.mp (fun hn ↦ h a hn ha))
    have hFin := LinearMap.finrank_le_finrank_of_injective hg
    rw [hZ] at hFin
    omega
  obtain ⟨a, ha, haz⟩ := hExists
  let E := actualGlobalUnitSectionEquiv M
  let t : unit X ⟶ M := E.symm a
  have ht : t ≠ 0 := by
    intro hz
    apply ha
    rw [← E.apply_symm_apply a, ← show t = E.symm a from rfl, hz]
    rfl
  refine ⟨t, ht, ?_⟩
  have hh := actualGlobalUnitSectionEquiv_pullback q idZ p hDiag M (unit Z) e.hom t
  have hCoeff : f (E t) = 0 := by
    change g (E (E.symm a)) = _
    rw [E.apply_symm_apply, haz]
  rw [hCoeff] at hh
  have hz : (unitPullbackIso p).inv ≫ (Scheme.Modules.pullback p).map t ≫ e.hom = 0 :=
    (actualGlobalUnitSectionEquiv (unit Z)).injective (hh.trans (by rfl))
  apply (cancel_mono e.hom).mp
  apply (cancel_epi (unitPullbackIso p).inv).mp
  simpa only [Category.assoc, comp_zero, zero_comp] using hz

end WP.AlgebraicGeometry.MarkedCurves
