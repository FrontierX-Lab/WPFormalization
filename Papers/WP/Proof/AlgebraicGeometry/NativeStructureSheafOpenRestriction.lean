import Papers.WP.Proof.AlgebraicGeometry.AffineDerivedH1Vanishing
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits

/-! The original additive structure sheaf, its structural action and actual open restrictions. -/
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace WP.AlgebraicGeometry.ProjectiveH1
open AffineH1

abbrev structureAb (X : Scheme.{u}) : AdditiveSheaves X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)

abbrev structureHasExt (X : Scheme.{u}) : HasExt.{u} (AdditiveSheaves X) :=
  hasExt_of_enoughInjectives _

def structureModuleSheaf (X : Scheme.{u}) {K : Type u} [CommRing K]
    (c : K →+* Γ(X, ⊤)) : TopCat.Sheaf (ModuleCat.{u} K) X :=
  (sheafCompose (Opens.grothendieckTopology X) (ModuleCat.restrictScalars.{u} c)).obj
    ((SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (op ⊤)
      (initialOpOfTerminal isTerminalTop)).obj (SheafOfModules.unit X.ringCatSheaf))

abbrev structureH1 (X : Scheme.{u}) {K : Type u} [CommRing K]
    (c : K →+* Γ(X, ⊤)) : ModuleCat.{u} K :=
  letI := structureHasExt X
  letI : Module K ((structureAb X).H 1) := cohomologyModule (structureModuleSheaf X c) 1
  ModuleCat.of K ((structureAb X).H 1)

section Restriction
variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]

abbrev openRestriction : AdditiveSheaves Y ⥤ AdditiveSheaves X :=
  f.isOpenEmbedding.sheafPullback AddCommGrpCat.{u}

instance openRestriction_additive : (openRestriction f).Additive where
  map_add := by intros; rfl

instance openRestriction_finiteLimits : PreservesFiniteLimits (openRestriction f) :=
  by
  dsimp only [openRestriction, Topology.IsOpenEmbedding.sheafPullback]
  infer_instance

instance openRestriction_finiteColimits : PreservesFiniteColimits (openRestriction f) := by
  refine @preservesFiniteColimits_of_natIso _ _ _ _ _ _
    (f.isOpenEmbedding.sheafPullbackIso AddCommGrpCat.{u}) ?_
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} f.base
  exact { preservesFiniteColimits := fun _ _ _ =>
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape }

theorem openRestriction_shortExact (S : ShortComplex (AdditiveSheaves Y))
    (hS : S.ShortExact) : (S.map (openRestriction f)).ShortExact :=
  hS.map_of_exact (openRestriction f)

def openRestriction_structureIso : (openRestriction f).obj (structureAb Y) ≅ structureAb X :=
  (SheafOfModules.toSheaf X.ringCatSheaf).mapIso (Scheme.Modules.restrictUnitIso f)

end Restriction

/-- The original tilde-self isomorphism, after forgetting only its module action. -/
def structureTildeIso (R : CommRingCat.{u}) :
    structureAb (Spec R) ≅ tildeAbSheaf (ModuleCat.of R R) :=
  (SheafOfModules.toSheaf (Spec R).ringCatSheaf).mapIso (tildeSelf (R := R)).symm

/-- A genuine short exact sequence with structure-sheaf kernel lifts sections on
an actual affine open chart; the middle and quotient sheaves remain arbitrary. -/
theorem affineChart_surjective {R : CommRingCat.{u}} {Y : Scheme.{u}}
    (f : Spec R ⟶ Y) [IsOpenImmersion f]
    {I Q : AdditiveSheaves Y} (i : structureAb Y ⟶ I) (p : I ⟶ Q)
    (w : i ≫ p = 0) (hS : (ShortComplex.mk i p w).ShortExact) :
    Function.Surjective (p.hom.app (op (f ''ᵁ ⊤))) := by
  let G := openRestriction f
  let S := ShortComplex.mk i p w
  let e := openRestriction_structureIso f ≪≫ structureTildeIso R
  let i' := e.inv ≫ G.map i
  let p' := G.map p
  have w' : i' ≫ p' = 0 := by
    simp only [i', p', Category.assoc, ← Functor.map_comp, w, Functor.map_zero,
      comp_zero]
  let T := ShortComplex.mk i' p' w'
  let E : T ≅ S.map G := ShortComplex.isoMk e.symm (Iso.refl _) (Iso.refl _)
    (by simp only [T, S, i', ShortComplex.map_f,
      Iso.symm_hom, Iso.refl_hom, Category.comp_id])
    (by simp only [T, S, p', ShortComplex.map_g,
      Iso.refl_hom, Category.id_comp, Category.comp_id])
  have hT : T.ShortExact := ShortComplex.shortExact_of_iso E.symm
    (openRestriction_shortExact f S hS)
  exact global_surjective_of_tilde_kernel (ModuleCat.of R R) i' p' w' hT

end WP.AlgebraicGeometry.ProjectiveH1
