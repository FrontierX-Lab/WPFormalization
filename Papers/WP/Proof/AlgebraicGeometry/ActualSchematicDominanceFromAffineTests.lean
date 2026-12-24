import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! A regular localization of an actual faithfully flat affine chart detects
the structure sheaf of its original open, also over nonreduced grounds. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

/-- An injective map of the original affine coefficients gives a schematically
dominant morphism of their spectra. -/
theorem actualSpecMap_isSchemeTheoreticallyDominant {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) :
    IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom f)) := by
  let v := Spec.map (CommRingCat.ofHom f)
  have hv : Function.Injective v.appTop.hom := by
    intro a b hab
    apply (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective
    apply hf
    have hNat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom f)
    exact (congrArg (fun m => m a) hNat).symm.trans
      ((congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of S)).hom x) hab).trans
        (congrArg (fun m => m b) hNat))
  refine ⟨?_⟩
  change v.ker = ⊥
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact (RingHom.injective_iff_ker_eq_bot _).mp hv

set_option maxHeartbeats 1300000 in
-- Read the original kernel on each affine open after its actual Cartesian restriction.
/-- A quasi-compact morphism is schematically dominant when on a covering
family of original affine opens it admits schematically dominant test arrows. -/
theorem actualSchematicDominance_of_affineFactorTests {X Y : Scheme.{0}}
    (f : X ⟶ Y) [QuasiCompact f] {ι : Type} (U : ι → Y.affineOpens)
    (hU : iSup (fun i => (U i).val) = ⊤)
    (tests : ∀ i, ∃ (Z : Scheme.{0}) (d : Z ⟶ X) (j : Z ⟶ Spec Γ(Y, (U i).val)),
      d ≫ f = j ≫ (U i).property.fromSpec ∧ IsSchemeTheoreticallyDominant j) :
    IsSchemeTheoreticallyDominant f := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top U hU ?_⟩
  intro i
  obtain ⟨Z, d, j, hj, hDom⟩ := tests i
  let : IsSchemeTheoreticallyDominant j := hDom
  let u := (U i).property.fromSpec
  let g := pullback.snd f u
  let k := pullback.lift d j hj
  have hk : k ≫ g = j := pullback.lift_snd _ _ _
  have hg : g.ker = ⊥ := bot_unique (by
    rw [← j.ker_eq_bot, ← hk]
    exact k.le_ker_comp g)
  let W : (Spec Γ(Y, (U i).val)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : Y.affineOpens := ⟨u ''ᵁ W.val, W.property.image_of_isOpenImmersion u⟩
  let ρ := (u.appIso W.val).inv.hom
  have hKer := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g (pullback.fst f u)
    u (IsPullback.of_hasPullback f u).flip W
  have hBot : (f.ker.ideal V).comap ρ = ⊥ := by
    rw [← hKer, hg, Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  have hρ := ConcreteCategory.bijective_of_isIso (u.appIso W.val).inv
  have hVanishing : f.ker.ideal V = ⊥ :=
    (Ideal.comap_injective_of_surjective ρ hρ.2)
      (hBot.trans (Ideal.comap_bot_of_injective ρ hρ.1).symm)
  have hV : V = U i := by
    apply Subtype.ext
    change u ''ᵁ ⊤ = (U i).val
    rw [Scheme.Hom.image_top_eq_opensRange, (U i).property.opensRange_fromSpec]
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply]
  exact Eq.ndrec (motive := fun W : Y.affineOpens => f.ker.ideal W = ⊥) hVanishing hV

/-- The literal test morphism for a regular coefficient on a faithfully flat
affine cover of an original affine open. -/
def actualRegularAffineCoverTest {Y : Scheme.{0}} (U : Y.affineOpens)
    (C : Type) [CommRing C] [Algebra Γ(Y, U.val) C] (a : C) :
    Spec (CommRingCat.of (Localization.Away a)) ⟶ Spec Γ(Y, U.val) :=
  Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away a))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, U.val) C))

/-- A genuine open containing the regular tests on faithfully flat affine
covers of the original affine charts is schematically dominant. -/
theorem actualOpen_schematicDominance_of_regularAffineCoverTests {Y : Scheme.{0}}
    (V : Y.Opens) [QuasiCompact V.ι] {ι : Type} (U : ι → Y.affineOpens)
    (hU : iSup (fun i => (U i).val) = ⊤)
    (tests : ∀ i, ∃ (C : Type) (_ : CommRing C) (_ : Algebra Γ(Y, (U i).val) C),
      Module.FaithfullyFlat Γ(Y, (U i).val) C ∧ ∃ a : C, IsRegular a ∧
        Set.range (actualRegularAffineCoverTest (U i) C a ≫ (U i).property.fromSpec) ⊆
          Set.range V.ι) :
    IsSchemeTheoreticallyDominant V.ι := by
  refine actualSchematicDominance_of_affineFactorTests V.ι U hU fun i => ?_
  obtain ⟨C, _, _, hFlat, a, hReg, hRange⟩ := tests i
  let := hFlat
  let j := actualRegularAffineCoverTest (U i) C a
  let k := IsOpenImmersion.lift V.ι (j ≫ (U i).property.fromSpec) hRange
  have hj : IsSchemeTheoreticallyDominant j := by
    have hLoc : Function.Injective (algebraMap C (Localization.Away a)) :=
      IsLocalization.injective _
        (Submonoid.powers_le.mpr (isRegular_iff_mem_nonZeroDivisors.mp hReg))
    unfold j actualRegularAffineCoverTest
    rw [← Spec.map_comp]
    exact actualSpecMap_isSchemeTheoreticallyDominant _
      (hLoc.comp (FaithfulSMul.algebraMap_injective Γ(Y, (U i).val) C))
  exact ⟨_, k, j, IsOpenImmersion.lift_fac _ _ _, hj⟩

end WP.AlgebraicGeometry.MarkedCurves
