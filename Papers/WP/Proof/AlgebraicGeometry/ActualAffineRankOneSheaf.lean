import Papers.WP.Proof.AlgebraicGeometry.ActualAffineLineUnitCocycle
import Papers.WP.Proof.AlgebraicGeometry.AffineAssociatedModuleBaseChange
import Papers.WP.Proof.AlgebraicGeometry.LocalMarkingLineDescent
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! A rank-one projective module on its original affine scheme gives a line
sheaf with actual Zariski frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace TensorProduct
open scoped AlgebraicGeometry

namespace WP.AlgebraicGeometry

private abbrev affineUnit (X : Scheme.{0}) :=
  SheafOfModules.unit X.ringCatSheaf

variable {R : CommRingCat.{0}} (M : ModuleCat.{0} R)

/-- The rank-one condition at a prime gives a frame on a basic open of
the same affine scheme. -/
theorem affineRankOneModule_hasPrincipalFrame [Module.FinitePresentation R M]
    [Module.Projective R M] (p : PrimeSpectrum R) (hp : Module.rankAtStalk (R := R) M p = 1) :
    ∃ f : R, f ∉ p.asIdeal ∧
      Nonempty (LocalizedModule.Away f M ≃ₗ[Localization.Away f] Localization.Away f) := by
  have hf := (Module.mem_freeLocus (R := R) (M := M) (p := p)).mp
    (by rw [(Module.freeLocus_eq_univ_iff (R := R) (M := M)).mpr inferInstance]; trivial)
  let : Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M) := hf
  let e : LocalizedModule p.asIdeal.primeCompl M ≃ₗ[Localization.AtPrime p.asIdeal]
      Localization.AtPrime p.asIdeal :=
    (Module.basisUnique Unit hp).repr ≪≫ₗ
      Finsupp.uniqueLinearEquiv _ _ Unit.unit
  exact localizedMarkingLine_spreads p e

set_option maxHeartbeats 900000 in
-- The localization identifications use the literal section-ring scalar actions.
/-- A principal affine module frame trivializes its associated sheaf
on that same basic open. -/
def affineTilde_principalFrame (f : R)
    (e : LocalizedModule.Away f M ≃ₗ[Localization.Away f] Localization.Away f) :
    (tilde M).restrict (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen f)) ≅
      affineUnit (Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen f)) := by
  let S := CommRingCat.of (Localization.Away f)
  letI : Algebra R S := inferInstanceAs (Algebra R (Localization.Away f))
  let a : R ⟶ S := CommRingCat.ofHom (algebraMap R S)
  let j : Spec S ⟶ Spec R := Spec.map a
  let U : (Spec R).Opens := PrimeSpectrum.basicOpen f
  have hj : IsOpenImmersion j := by
    dsimp [j, a, S]
    infer_instance
  let e₀ : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of S (S ⊗[R] M) :=
    eqToIso (affineCoefficientExtension_obj (S := S) M)
  let e₁ : S ⊗[R] M ≃ₗ[S] S :=
    (LocalizedModule.equivTensorProduct (.powers f) M).symm.trans e
  let eS : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of S S := e₀ ≪≫ e₁.toModuleIso
  let isoSpec : (tilde M).restrict j ≅ affineUnit (Spec S) :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app (tilde M) ≪≫
      (MarkedCurves.affineAssociatedModuleBaseChangeIso a).app M ≪≫
      (tilde.functor S).mapIso eS ≪≫ tildeSelf
  let k := (basicOpenIsoSpecAway f).hom
  have hk : k ≫ j = U.ι := basicOpenIsoSpecAway_hom_SpecMap f
  have transfer (N : (Spec R).Modules) :
      N.restrict U.ι ≅ (Scheme.Modules.restrictFunctor k).obj (N.restrict j) :=
    (Scheme.Modules.restrictFunctorCongr hk.symm).app N ≪≫
      (Scheme.Modules.restrictFunctorComp k j).app N
  exact transfer (tilde M) ≪≫ (Scheme.Modules.restrictFunctor k).mapIso isoSpec ≪≫
    Scheme.Modules.restrictUnitIso k

/-- The sheaf associated to a rank-one projective module has a unit frame
on an original basic open about every prime. -/
theorem affineTilde_rankOne_localFrames [Module.FinitePresentation R M] [Module.Projective R M]
    (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = 1) (p : Spec R) :
    ∃ (U : (Spec R).Opens), p ∈ U ∧
      Nonempty ((tilde M).restrict U.ι ≅ affineUnit U.toScheme) := by
  obtain ⟨f, hf, ⟨e⟩⟩ := affineRankOneModule_hasPrincipalFrame M p (h p)
  exact ⟨PrimeSpectrum.basicOpen f, hf, ⟨affineTilde_principalFrame M f e⟩⟩

/-- The actual affine sheaf is locally free, with one generator on
each chosen original basic open. -/
theorem affineTilde_rankOne_locallyFree [Module.FinitePresentation R M] [Module.Projective R M]
    (h : ∀ p : PrimeSpectrum R, Module.rankAtStalk (R := R) M p = 1) :
    (tilde M).IsLocallyFree := by
  classical
  let X := Spec R
  let N := tilde M
  choose U hU e using affineTilde_rankOne_localFrames M h
  have hcover : iSup U = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let overFrame (x : X) : N.over (U x) ≅ (affineUnit X).over (U x) :=
    (Scheme.Modules.overEquiv (U x)).fullyFaithfulFunctor.preimageIso
      ((Scheme.Modules.overFunctorEquiv (U x)).app N ≪≫ (e x).some ≪≫
        (Scheme.Modules.restrictUnitIso (U x).ι).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (U x)).app (affineUnit X)).symm)
  let freeOne (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (U x)) PUnit ≅ N.over (U x) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (U x))) ≪≫
      (overFrame x).symm
  let q : SheafOfModules.LocalGeneratorsData N :=
    { I := X
      X := U
      coversTop := (Opens.coversTop_iff X U).mpr hcover
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (freeOne x).isIso_hom
  exact q.isLocallyFree

section Cech

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
  (u : (B ⊗[A] B)ˣ)
  (diagonal : affineLineCechDiagonal (u : B ⊗[A] B) = 1)
  (cocycle : affineLineCech₁₂ (u : B ⊗[A] B) * affineLineCech₂₃ (u : B ⊗[A] B) =
    affineLineCech₁₃ (u : B ⊗[A] B))

/-- The sheaf descending the original Čech unit to the original affine scheme. -/
def recoveredAffineCechLineSheaf : (Spec (CommRingCat.of A)).Modules :=
  tilde (R := CommRingCat.of A) (recoveredAffineLineOfCechUnit u diagonal cocycle)

/-- The recovered sheaf is locally free on the original affine scheme. -/
theorem recoveredAffineCechLineSheaf_locallyFree :
    (recoveredAffineCechLineSheaf u diagonal cocycle).IsLocallyFree := by
  obtain ⟨hfp, hp, hr⟩ := recoveredAffineLineOfCechUnit_lineProperties u diagonal cocycle
  let := hfp
  let := hp
  exact affineTilde_rankOne_locallyFree _ hr

/-- Pullback to the original faithfully flat affine cover recovers its
literal trivial line with the descended coefficient frame. -/
def recoveredAffineCechLineSheaf_pullback :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
      (recoveredAffineCechLineSheaf u diagonal cocycle) ≅ affineUnit (Spec (CommRingCat.of B)) := by
  let a := CommRingCat.ofHom (algebraMap A B)
  let M := recoveredAffineLineOfCechUnit u diagonal cocycle
  let e : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of B B :=
    eqToIso (affineCoefficientExtension_obj (S := B) M) ≪≫
      (recoveredAffineLineOfCechUnit_linearEquiv u diagonal cocycle).toModuleIso
  exact (MarkedCurves.affineAssociatedModuleBaseChangeIso a).app M ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso e ≪≫ tildeSelf

end Cech

end WP.AlgebraicGeometry
