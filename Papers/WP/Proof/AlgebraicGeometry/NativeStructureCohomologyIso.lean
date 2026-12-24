import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyZero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry CategoryTheory.Abelian

namespace WP.AlgebraicGeometry.CurveGenus

variable {X Y : Scheme.{u}}

private def restrictIsoComp (e : X ≅ Y) :
    openRestriction e.hom ⋙ openRestriction e.inv ≅ 𝟭 (AdditiveSheaves Y) := by
  let F := e.hom.isOpenEmbedding.functor
  let G := e.inv.isOpenEmbedding.functor
  letI := Topology.IsOpenEmbedding.functor_isContinuous e.hom.isOpenEmbedding
  letI := Topology.IsOpenEmbedding.functor_isContinuous e.inv.isOpenEmbedding
  let J := Opens.grothendieckTopology (Y : TopCat)
  let K := Opens.grothendieckTopology (X : TopCat)
  let I : G ⋙ F ≅ 𝟭 _ := NatIso.ofComponents (fun U => eqToIso (by
    change e.hom ''ᵁ (e.inv ''ᵁ U) = U
    rw [Scheme.Hom.inv_image, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.opensRange_of_isIso, top_inf_eq]))
    (fun _ => Subsingleton.elim _ _)
  exact Functor.sheafPushforwardContinuousComp' I AddCommGrpCat.{u} J K J ≪≫
    Functor.sheafPushforwardContinuousId AddCommGrpCat.{u} J

private def restrictIsoEquivalence (e : X ≅ Y) : AdditiveSheaves Y ≌ AdditiveSheaves X :=
  CategoryTheory.Equivalence.mk (openRestriction e.hom) (openRestriction e.inv)
    (restrictIsoComp e).symm (restrictIsoComp e.symm)

private abbrev constantIntegers (Z : Scheme.{u}) : AdditiveSheaves Z :=
  (constantSheaf (Opens.grothendieckTopology (Z : TopCat)) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift ℤ))

private def restrictConstantIntegersIso (f : X ⟶ Y) [IsOpenImmersion f] :
    (openRestriction f).obj (constantIntegers Y) ≅ constantIntegers X := by
  let J := Opens.grothendieckTopology (Y : TopCat)
  let K := Opens.grothendieckTopology (X : TopCat)
  let A := AddCommGrpCat.{u}
  let adj := (TopCat.Sheaf.pullbackPushforwardAdjunction A f.base).ofNatIsoLeft
    (f.isOpenEmbedding.sheafPullbackIso A)
  let total := (constantSheafAdj J A isTerminalTop).comp adj
  let evaluationIso : TopCat.Sheaf.pushforward A f.base ⋙
      (sheafSections J A).obj (op ⊤) ≅ (sheafSections K A).obj (op ⊤) := Iso.refl _
  exact ((total.ofNatIsoRight evaluationIso).leftAdjointUniq
    (constantSheafAdj K A isTerminalTop)).app _

private lemma restrictStructure_coefficients {E : Type u} [Field E]
    (p : X ⟶ Spec (CommRingCat.of E)) (q : Y ⟶ Spec (CommRingCat.of E))
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ q = p) (a : E) :
    (openRestriction f).map
        (coefficientAction (structureModuleSheaf Y (GroundSections.constants q).hom) a) ≫
      (openRestriction_structureIso f).hom =
    (openRestriction_structureIso f).hom ≫
      coefficientAction (structureModuleSheaf X (GroundSections.constants p).hom) a := by
  ext U x
  let V := f ''ᵁ U.unop
  let iY : op (⊤ : Y.Opens) ⟶ op V := (homOfLE le_top).op
  let iX : op (⊤ : X.Opens) ⟶ U := (homOfLE le_top).op
  let F := (f.appIso U.unop).hom
  change Γ(Y, V) at x
  have hComm : Y.presheaf.map iY ≫ F = f.appTop ≫ X.presheaf.map iX := by
    change Y.presheaf.map iY ≫ (f.appIso U.unop).hom = _
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    rfl
  have hBase : f.appTop (GroundSections.constants q a) = GroundSections.constants p a := by
    have h := congrArg (fun c : CommRingCat.of E ⟶ Γ(X, ⊤) => c a)
      (GroundSections.constants_naturality f q)
    rwa [hf] at h
  change F (Y.presheaf.map iY (GroundSections.constants q a) * x) =
    X.presheaf.map iX (GroundSections.constants p a) * F x
  rw [map_mul]
  congr 1
  change (Y.presheaf.map iY ≫ F) (GroundSections.constants q a) = _
  rw [hComm]
  change X.presheaf.map iX (f.appTop (GroundSections.constants q a)) = _
  rw [hBase]

private def precompExtIso {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {A B : C} (e : A ≅ B) (D : C) (n : ℕ) : Ext B D n ≃+ Ext A D n where
  toAddHom := ((Ext.mk₀ e.hom).precomp D (zero_add n)).toAddHom
  invFun z := (Ext.mk₀ e.inv).comp z (zero_add n)
  left_inv z := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp z (zero_add n)) (zero_add n) = z
    simp
  right_inv z := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp z (zero_add n)) (zero_add n) = z
    simp

private def postcompExtIso {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {A B : C} (e : A ≅ B) (D : C) (n : ℕ) : Ext D A n ≃+ Ext D B n where
  toAddHom := ((Ext.mk₀ e.hom).postcomp D (add_zero n)).toAddHom
  invFun z := z.comp (Ext.mk₀ e.inv) (add_zero n)
  left_inv z := by
    change (z.comp (Ext.mk₀ e.hom) (add_zero n)).comp (Ext.mk₀ e.inv) (add_zero n) = z
    simp
  right_inv z := by
    change (z.comp (Ext.mk₀ e.inv) (add_zero n)).comp (Ext.mk₀ e.hom) (add_zero n) = z
    simp

/-- A scheme isomorphism transports each actual native structure-sheaf
cohomology group as an additive group, with no choice of coefficient field. -/
def nativeStructureCohomologyAddIso (e : X ≅ Y) (n : ℕ) :
    letI := structureHasExt X
    letI := structureHasExt Y
    (structureAb Y).H n ≃+ (structureAb X).H n := by
  let G := openRestriction e.hom
  let C := restrictConstantIntegersIso e.hom
  let D := openRestriction_structureIso e.hom
  letI := structureHasExt X
  letI := structureHasExt Y
  letI : G.IsEquivalence := (restrictIsoEquivalence e).isEquivalence_functor
  let A := AddEquiv.ofBijective (G.mapExtAddHom (constantIntegers Y) (structureAb Y) n)
    (G.mapExt_bijective_of_preservesInjectiveObjects _ _ n)
  exact A.trans ((precompExtIso C.symm _ n).trans (postcompExtIso D _ n))

/-- A scheme isomorphism over the ground field transports the original native
cohomology with its structural scalar action in every degree. -/
def nativeStructureCohomologyIso {E : Type u} [Field E]
    (p : X ⟶ Spec (CommRingCat.of E)) (q : Y ⟶ Spec (CommRingCat.of E))
    (e : X ≅ Y) (he : e.hom ≫ q = p) (n : ℕ) :
    nativeStructureCohomology q n ≃ₗ[E] nativeStructureCohomology p n := by
  let G := openRestriction e.hom
  let C := restrictConstantIntegersIso e.hom
  let D := openRestriction_structureIso e.hom
  letI := structureHasExt X
  letI := structureHasExt Y
  letI : G.IsEquivalence := (restrictIsoEquivalence e).isEquivalence_functor
  let A := AddEquiv.ofBijective (G.mapExtAddHom (constantIntegers Y) (structureAb Y) n)
    (G.mapExt_bijective_of_preservesInjectiveObjects _ _ n)
  refine { __ := A.trans ((precompExtIso C.symm _ n).trans (postcompExtIso D _ n))
           map_smul' := ?_ }
  intro a z
  let PY := coefficientAction (structureModuleSheaf Y (GroundSections.constants q).hom) a
  let PX := coefficientAction (structureModuleSheaf X (GroundSections.constants p).hom) a
  change ((Ext.mk₀ C.inv).comp
      ((z.comp (Ext.mk₀ PY) (add_zero n)).mapExactFunctor G) (zero_add n)).comp
      (Ext.mk₀ D.hom) (add_zero n) =
    (((Ext.mk₀ C.inv).comp (z.mapExactFunctor G) (zero_add n)).comp
      (Ext.mk₀ D.hom) (add_zero n)).comp (Ext.mk₀ PX) (add_zero n)
  have h : G.map PY ≫ D.hom = D.hom ≫ PX :=
    restrictStructure_coefficients p q e.hom he a
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, h]

end WP.AlgebraicGeometry.CurveGenus
