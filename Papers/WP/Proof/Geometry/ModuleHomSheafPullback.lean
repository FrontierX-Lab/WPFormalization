import Papers.WP.Proof.Geometry.ModuleHomSheafRestriction
import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackRestriction
import Papers.WP.Proof.Geometry.Node.ActualNativeExtSheafMapCoherence

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u
namespace WP.Geometry.ModuleHomSheaf.Pullback

/-- Multiplication by an actual global regular section, on an arbitrary module sheaf. -/
def scalarEnd (X : Scheme.{u}) (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M where
  val.app U := ModuleCat.ofHom
    { toFun := fun x : Γ(M, U.unop) =>
        X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r • x
      map_add' := by
        intro x y
        change Γ(M, U.unop) at x y
        exact smul_add _ _ _
      map_smul' := by
        intro a x
        change Γ(X, U.unop) at a
        change Γ(M, U.unop) at x
        exact smul_comm _ a x }
  val.naturality := by
    intro U V g
    ext x
    change Γ(M, U.unop) at x
    change X.presheaf.map (homOfLE (show V.unop ≤ ⊤ from le_top)).op r •
        (show Γ(M, V.unop) from M.val.map g x) =
      M.val.map g (X.presheaf.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r • x)
    erw [PresheafOfModules.map_smul]
    congr 1
    exact X.presheaf.map_comp_apply _ _ r

@[simp] theorem scalarEnd_app (X : Scheme.{u}) (M : X.Modules) (r : Γ(X, ⊤))
    (U : X.Opens) (x : Γ(M, U)) :
    (scalarEnd X M r).val.app (op U) x =
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r • x := rfl

/-- The over-site equivalence retains every actual component on the open subscheme. -/
theorem homSectionSchemeEquiv_app (X : Scheme.{u}) (M N : X.Modules)
    (U : X.Opens) (a : HomSection X M N U) (V : U.toScheme.Opens)
    (x : Γ(M, U.ι ''ᵁ V)) :
    (homSectionSchemeEquiv X M N U a).val.app (op V) x =
      a.val.app (op (Over.mk (homOfLE (U.ι_image_le V)))) x := by
  rfl

section AdjointCalculus
variable {C D : Type*} [Category* C] [Category* D]
variable {F F' : C ⥤ D} {G G' : D ⥤ C}

/-- Exact normalization of the old adjoint-uniqueness comparison, as a true mate. -/
theorem leftAdjointUniq_inv_eq_mate (a : F ⊣ G) (b : F' ⊣ G') (e : G ≅ G') :
    (Adjunction.leftAdjointUniq (a.ofNatIsoRight e) b).inv =
      (conjugateEquiv a b).symm e.hom := by
  ext M
  apply (b.homEquiv _ _).injective
  rw [Adjunction.leftAdjointUniq_inv_app,
    Adjunction.homEquiv_leftAdjointUniq_hom_app]
  change a.unit.app M ≫ e.hom.app (F.obj M) =
    b.unit.app M ≫ G'.map (((conjugateEquiv a b).symm e.hom).app M)
  exact unit_conjugateEquiv_symm a b e.hom M

/-- A whole mate is determined by its genuine adjunction-unit square. -/
theorem conjugate_eq_of_unit (a : F ⊣ G) (b : F' ⊣ G')
    (α : F' ⟶ F) (β : G ⟶ G')
    (h : ∀ M, a.unit.app M ≫ β.app (F.obj M) = b.unit.app M ≫ G'.map (α.app M)) :
    conjugateEquiv a b α = β := by
  have he : α = (conjugateEquiv a b).symm β := by
    ext M
    apply (b.homEquiv _ _).injective
    change b.unit.app M ≫ G'.map (α.app M) =
      b.unit.app M ≫ G'.map (((conjugateEquiv a b).symm β).app M)
    exact (h M).symm.trans (unit_conjugateEquiv_symm a b β M)
  exact (congrArg (conjugateEquiv a b) he).trans (Equiv.apply_symm_apply _ _)

/-- Inverse normalization follows from the exact whole mate, with no component selection. -/
theorem conjugate_inverse (a : F ⊣ G) (b : F' ⊣ G')
    (α : F' ≅ F) (β : G ≅ G') (h : conjugateEquiv a b α.hom = β.hom) :
    conjugateEquiv b a α.inv = β.inv := by
  rw [← cancel_epi β.hom, Iso.hom_inv_id, ← h]
  exact conjugateEquiv_comm a b (by simp)

theorem conjugate_chain7 {L₀ L₁ L₂ L₃ L₄ L₅ L₆ L₇ : C ⥤ D}
    {R₀ R₁ R₂ R₃ R₄ R₅ R₆ R₇ : D ⥤ C}
    (a₀ : L₀ ⊣ R₀) (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃)
    (a₄ : L₄ ⊣ R₄) (a₅ : L₅ ⊣ R₅) (a₆ : L₆ ⊣ R₆) (a₇ : L₇ ⊣ R₇)
    (t₁ : L₀ ⟶ L₁) (t₂ : L₁ ⟶ L₂) (t₃ : L₂ ⟶ L₃) (t₄ : L₃ ⟶ L₄)
    (t₅ : L₄ ⟶ L₅) (t₆ : L₅ ⟶ L₆) (t₇ : L₆ ⟶ L₇) :
    conjugateEquiv a₇ a₀ ((((((t₁ ≫ t₂) ≫ t₃) ≫ t₄) ≫ t₅) ≫ t₆) ≫ t₇) =
      conjugateEquiv a₇ a₆ t₇ ≫ conjugateEquiv a₆ a₅ t₆ ≫
        conjugateEquiv a₅ a₄ t₅ ≫ conjugateEquiv a₄ a₃ t₄ ≫
          conjugateEquiv a₃ a₂ t₃ ≫ conjugateEquiv a₂ a₁ t₂ ≫
            conjugateEquiv a₁ a₀ t₁ := by
  rw [← conjugateEquiv_comp a₇ a₆ a₀,
    ← conjugateEquiv_comp a₆ a₅ a₀, ← conjugateEquiv_comp a₅ a₄ a₀,
    ← conjugateEquiv_comp a₄ a₃ a₀, ← conjugateEquiv_comp a₃ a₂ a₀,
    ← conjugateEquiv_comp a₂ a₁ a₀]

end AdjointCalculus

section Pasting
variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂]
  [Category* D₀] [Category* D₁] [Category* D₂]
variable {F₀ : C₀ ⥤ D₀} {F₁ : C₁ ⥤ D₁} {F₂ : C₂ ⥤ D₂}
  {S₀ : C₀ ⥤ C₁} {S₁ : C₁ ⥤ C₂} {S : C₀ ⥤ C₂}
  {T₀ : D₀ ⥤ D₁} {T₁ : D₁ ⥤ D₂} {T : D₀ ⥤ D₂}

/-- The ordinary pasting of TWO actual commuting restriction squares. -/
def pasteSquareIso (a : F₀ ⋙ T₀ ≅ S₀ ⋙ F₁) (b : F₁ ⋙ T₁ ≅ S₁ ⋙ F₂)
    (cS : S ≅ S₀ ⋙ S₁) (cT : T ≅ T₀ ⋙ T₁) : F₀ ⋙ T ≅ S ⋙ F₂ :=
  Functor.isoWhiskerLeft F₀ cT ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight a T₁ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft S₀ b ≪≫ (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight cS.symm F₂

/-- Pasting preserves the actual transported local arrow, not just object isomorphisms. -/
theorem pasteSquareIso_map
    (a : F₀ ⋙ T₀ ≅ S₀ ⋙ F₁) (b : F₁ ⋙ T₁ ≅ S₁ ⋙ F₂)
    (cS : S ≅ S₀ ⋙ S₁) (cT : T ≅ T₀ ⋙ T₁)
    {M N : C₀} (φ : S₀.obj M ⟶ S₀.obj N) :
    (pasteSquareIso a b cS cT).hom.app M ≫
      F₂.map (cS.hom.app M ≫ S₁.map φ ≫ cS.inv.app N) ≫
        (pasteSquareIso a b cS cT).inv.app N =
    cT.hom.app (F₀.obj M) ≫
      T₁.map (a.hom.app M ≫ F₁.map φ ≫ a.inv.app N) ≫ cT.inv.app (F₀.obj N) := by
  simp only [pasteSquareIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc, Category.id_comp]
  simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc,
    Iso.inv_hom_id_app]
  have hm : F₂.map (S₁.map φ ≫ 𝟙 ((S₀ ⋙ S₁).obj N)) = F₂.map (S₁.map φ) :=
    congrArg F₂.map (Category.comp_id _)
  rw [hm]
  have hn : T₁.map (F₁.map φ) ≫ b.hom.app (S₀.obj N) =
      b.hom.app (S₀.obj M) ≫ F₂.map (S₁.map φ) := b.hom.naturality φ
  rw [← reassoc_of% hn]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

variable {R₀ : D₀ ⥤ C₀} {R₁ : D₁ ⥤ C₁} {R₂ : D₂ ⥤ C₂}
  {P₀ : C₁ ⥤ C₀} {P₁ : C₂ ⥤ C₁} {P : C₂ ⥤ C₀}
  {Q₀ : D₁ ⥤ D₀} {Q₁ : D₂ ⥤ D₁} {Q : D₂ ⥤ D₀}

/-- Pasting the same two right-adjoint squares in the reverse order. -/
def pasteRightSquareIso
    (e₀ : Q₀ ⋙ R₀ ≅ R₁ ⋙ P₀) (e₁ : Q₁ ⋙ R₁ ≅ R₂ ⋙ P₁)
    (dS : P₁ ⋙ P₀ ≅ P) (dT : Q₁ ⋙ Q₀ ≅ Q) : Q ⋙ R₀ ≅ R₂ ⋙ P :=
  Functor.isoWhiskerRight dT.symm R₀ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Q₁ e₀ ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e₁ P₀ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft R₂ dS

/-- Pasting of actual left-adjoint comparisons is determined by pasting their right mates. -/
theorem pasteSquareIso_mate
    (a₀ : F₀ ⊣ R₀) (a₁ : F₁ ⊣ R₁) (a₂ : F₂ ⊣ R₂)
    (s₀ : S₀ ⊣ P₀) (s₁ : S₁ ⊣ P₁) (s : S ⊣ P)
    (t₀ : T₀ ⊣ Q₀) (t₁ : T₁ ⊣ Q₁) (t : T ⊣ Q)
    (a : F₀ ⋙ T₀ ≅ S₀ ⋙ F₁) (b : F₁ ⋙ T₁ ≅ S₁ ⋙ F₂)
    (cS : S ≅ S₀ ⋙ S₁) (cT : T ≅ T₀ ⋙ T₁)
    (dS : P₁ ⋙ P₀ ≅ P) (dT : Q₁ ⋙ Q₀ ≅ Q)
    (e₀ : Q₀ ⋙ R₀ ≅ R₁ ⋙ P₀) (e₁ : Q₁ ⋙ R₁ ≅ R₂ ⋙ P₁)
    (hcS : conjugateEquiv (s₀.comp s₁) s cS.hom = dS.hom)
    (hcT : conjugateEquiv (t₀.comp t₁) t cT.hom = dT.hom)
    (ha : conjugateEquiv (a₀.comp t₀) (s₀.comp a₁) a.inv = e₀.hom)
    (hb : conjugateEquiv (a₁.comp t₁) (s₁.comp a₂) b.inv = e₁.hom) :
    conjugateEquiv (a₀.comp t) (s.comp a₂) (pasteSquareIso a b cS cT).inv =
      (pasteRightSquareIso e₀ e₁ dS dT).hom := by
  change conjugateEquiv (a₀.comp t) (s.comp a₂)
    ((((((Functor.whiskerRight cS.hom F₂ ≫
      (Functor.associator S₀ S₁ F₂).hom) ≫ Functor.whiskerLeft S₀ b.inv) ≫
        (Functor.associator S₀ F₁ T₁).inv) ≫ Functor.whiskerRight a.inv T₁) ≫
          (Functor.associator F₀ T₀ T₁).hom) ≫ Functor.whiskerLeft F₀ cT.inv) = _
  rw [conjugate_chain7 (s.comp a₂) ((s₀.comp s₁).comp a₂)
    (s₀.comp (s₁.comp a₂)) (s₀.comp (a₁.comp t₁))
    ((s₀.comp a₁).comp t₁) ((a₀.comp t₀).comp t₁)
    (a₀.comp (t₀.comp t₁)) (a₀.comp t)]
  rw [conjugateEquiv_whiskerLeft, conjugate_inverse _ _ _ _ hcT,
    conjugateEquiv_associator_hom, conjugateEquiv_whiskerRight, ha,
    conjugate_inverse _ _ _ _ (conjugateEquiv_associator_hom s₀ a₁ t₁),
    conjugateEquiv_whiskerLeft, hb, conjugateEquiv_associator_hom,
    conjugateEquiv_whiskerRight, hcS]
  rfl

end Pasting

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- This whole scalar square follows from actual O-linearity for ANY coefficient map.
The target module is kept abstract; no concrete derived construction is unfolded. -/
theorem scalarEnd_coefficient (M : Y.Modules) (P : X.Modules)
    (θ : M ⟶ (Scheme.Modules.pushforward f).obj P) (r : Γ(Y, ⊤)) :
    scalarEnd Y M r ≫ θ = θ ≫
      (Scheme.Modules.pushforward f).map (scalarEnd X P (f.appTop r)) := by
  ext U x
  let rU := Y.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r
  have h := (θ.val.app (op U)).hom.map_smul rU x
  change θ.val.app (op U) (rU • x) =
    f.app U rU • (show Γ(P, f ⁻¹ᵁ U) from θ.val.app (op U) x) at h
  change θ.val.app (op U) (rU • x) =
    X.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op (f.appTop r) •
      (show Γ(P, f ⁻¹ᵁ U) from θ.val.app (op U) x)
  exact (WP.Geometry.NativeExtWhole.schemeAppTop_restrict f U r) ▸ h

/-- Arbitrary pullback preserves actual scalar endomorphisms via the original f# map. -/
theorem scalarEnd_pullback (M : Y.Modules) (r : Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).map (scalarEnd Y M r) =
      scalarEnd X ((Scheme.Modules.pullback f).obj M) (f.appTop r) := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pushforward f
  let a := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (a.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have h : scalarEnd Y M r ≫ a.unit.app M =
      a.unit.app M ≫ G.map (F.map (scalarEnd Y M r)) := a.unit.naturality _
  rw [← h]
  exact scalarEnd_coefficient f M (F.obj M) (a.unit.app M) r

/-- The scalar square is a consequence of O-linearity on the same scheme. -/
theorem scalarEnd_naturality (X : Scheme.{u}) {M N : X.Modules}
    (a : M ⟶ N) (r : Γ(X, ⊤)) :
    scalarEnd X M r ≫ a = a ≫ scalarEnd X N r := by
  ext U x
  change a.val.app (op U)
      (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r • x) =
    X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r •
      (show Γ(N, U) from a.val.app (op U) x)
  exact (a.val.app (op U)).hom.map_smul _ _

/-- Scalar transport from the ACTUAL section over U to its open subscheme. -/
theorem topIso_scalar_restrict (Y : Scheme.{u}) (U : Y.Opens) (r : Γ(Y, U))
    (V : U.toScheme.Opens) :
    U.toScheme.presheaf.map (homOfLE le_top).op (U.topIso.inv r) =
      Y.presheaf.map (homOfLE (U.ι_image_le V)).op r := by
  change Y.presheaf.map (U.ι.opensFunctor.map (homOfLE (show V ≤ ⊤ from le_top))).op
      (Y.presheaf.map (eqToHom U.ι_image_top).op r) = _
  rw [← Y.presheaf.map_comp_apply]
  rfl

/-- The genuine over-site/scheme equivalence has the correct O(U)-scalar action. -/
theorem homSectionSchemeEquiv_smul (Y : Scheme.{u}) (M N : Y.Modules)
    (U : Y.Opens) (r : Γ(Y, U)) (a : HomSection Y M N U) :
    homSectionSchemeEquiv Y M N U (r • a) =
      homSectionSchemeEquiv Y M N U a ≫
        scalarEnd U.toScheme (N.restrict U.ι) (U.topIso.inv r) := by
  ext V x
  change (homSectionSchemeEquiv Y M N U (r • a)).val.app (op V) x =
    ((homSectionSchemeEquiv Y M N U a) ≫
      scalarEnd U.toScheme (N.restrict U.ι) (U.topIso.inv r)).val.app (op V) x
  rw [homSectionSchemeEquiv_app, smul_app, SheafOfModules.comp_val,
    PresheafOfModules.comp_app, ModuleCat.comp_apply, scalarEnd_app]
  change Y.presheaf.map (homOfLE (U.ι_image_le V)).op r •
      a.val.app (op (Over.mk (homOfLE (U.ι_image_le V)))) x =
    (U.ι.appIso V).inv
      (U.toScheme.presheaf.map (homOfLE le_top).op (U.topIso.inv r)) •
        (show Γ(N, U.ι ''ᵁ V) from
          (homSectionSchemeEquiv Y M N U a).val.app (op V) x)
  rw [homSectionSchemeEquiv_app, topIso_scalar_restrict, Scheme.Opens.ι_appIso]
  rfl

/-- The real restricted f# sends the real local section to the expected preimage section. -/
theorem openChartMap_appTop (U : Y.Opens) (r : Γ(Y, U)) :
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).appTop (U.topIso.inv r) =
      (f ⁻¹ᵁ U).topIso.inv (f.app U r) := by
  simp only [WP.Geometry.ThreeChartLineSheaf.openChartMap, Scheme.Hom.appTop,
    Scheme.Hom.resLE_app_top, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  rw [Scheme.Hom.appLE_eq_app]

section GeneralOpenSquare
variable {X' Y' : Scheme.{u}} (g : X' ⟶ Y')
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : g ≫ j = i ≫ f)

/-- The actual pushforward square for an honest commuting pair of open immersions. -/
def squarePushforwardIso :
    Scheme.Modules.pushforward i ⋙ Scheme.Modules.pushforward f ≅
      Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward j :=
  Scheme.Modules.pushforwardComp i f ≪≫
    Scheme.Modules.pushforwardCongr h.symm ≪≫ (Scheme.Modules.pushforwardComp g j).symm

/-- Canonical pullback of the same square, using the actual restriction adjunctions. -/
def squareRestrictionIso :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor i ≅
      Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback g :=
  Adjunction.leftAdjointUniq
    (((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction i)).ofNatIsoRight
        (squarePushforwardIso f g i j h))
    ((Scheme.Modules.restrictAdjunction j).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g))

theorem squareRestrictionIso_inv_mate :
    (squareRestrictionIso f g i j h).inv =
      (conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
          (Scheme.Modules.restrictAdjunction i))
        ((Scheme.Modules.restrictAdjunction j).comp
          (Scheme.Modules.pullbackPushforwardAdjunction g))).symm
            (squarePushforwardIso f g i j h).hom :=
  leftAdjointUniq_inv_eq_mate _ _ _

/-- The actual map on a local morphism through the actual square. -/
def squarePullMap (M N : Y.Modules) (a : M.restrict j ⟶ N.restrict j) :
    ((Scheme.Modules.pullback f).obj M).restrict i ⟶
      ((Scheme.Modules.pullback f).obj N).restrict i :=
  (squareRestrictionIso f g i j h).hom.app M ≫
    (Scheme.Modules.pullback g).map a ≫ (squareRestrictionIso f g i j h).inv.app N

end GeneralOpenSquare

/-- The old chart comparison is exactly the canonical comparison of the original square. -/
theorem oldRestrictionIso_eq_square (U : Y.Opens) :
    WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U =
      squareRestrictionIso f (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)
        (f ⁻¹ᵁ U).ι U.ι (WP.Geometry.ThreeChartLineSheaf.openChartMap_triangle f U) := rfl

/-- Stock composition of restrictions has the same actual pushforward mate. -/
theorem restrictFunctorComp_mate {A B C : Scheme.{u}} (i : A ⟶ B) (j : B ⟶ C)
    [IsOpenImmersion i] [IsOpenImmersion j] :
    conjugateEquiv
      ((Scheme.Modules.restrictAdjunction j).comp (Scheme.Modules.restrictAdjunction i))
      (Scheme.Modules.restrictAdjunction (i ≫ j))
        (Scheme.Modules.restrictFunctorComp i j).hom =
      (Scheme.Modules.pushforwardComp i j).hom := by
  apply conjugate_eq_of_unit
  intro M
  ext U x
  simp only [Adjunction.comp_unit_app,
    Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app, ConcreteCategory.comp_apply]
  change M.presheaf.map _ (M.presheaf.map _ x) =
    M.presheaf.map _ (M.presheaf.map _ x)
  rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
  rfl

section NestedOpenSquares
variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
  (g : X₁ ⟶ Y₁) (q : X₂ ⟶ Y₂)
  (i : X₁ ⟶ X) (i' : X₂ ⟶ X₁) (j : Y₁ ⟶ Y) (j' : Y₂ ⟶ Y₁)
  [IsOpenImmersion i] [IsOpenImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j']
  (h₀ : g ≫ j = i ≫ f) (h₁ : q ≫ j' = i' ≫ g)

include h₀ h₁ in
omit [IsOpenImmersion i] [IsOpenImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j'] in
theorem nestedSquare_comm : q ≫ (j' ≫ j) = (i' ≫ i) ≫ f := by
  rw [← Category.assoc, h₁, Category.assoc, h₀, ← Category.assoc]

omit [IsOpenImmersion i] [IsOpenImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j'] in
/-- The two original pushforward squares paste to the original composite square. -/
theorem squarePushforwardIso_comp :
    pasteRightSquareIso (squarePushforwardIso f g i j h₀)
      (squarePushforwardIso g q i' j' h₁)
      (Scheme.Modules.pushforwardComp j' j) (Scheme.Modules.pushforwardComp i' i) =
    squarePushforwardIso f q (i' ≫ i) (j' ≫ j)
      (nestedSquare_comm f g q i i' j j' h₀ h₁) := by
  ext M U x
  simp only [pasteRightSquareIso, squarePushforwardIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app,
    Scheme.Modules.Hom.comp_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, ConcreteCategory.comp_apply,
    Category.comp_id, Category.id_comp]
  change M.presheaf.map _ (M.presheaf.map _ x) = M.presheaf.map _ x
  rw [← M.presheaf.map_comp_apply]
  rfl

/-- Coherence for the whole canonical comparison is proved, rather than supplied as a field. -/
theorem squareRestrictionIso_comp :
    pasteSquareIso (squareRestrictionIso f g i j h₀)
      (squareRestrictionIso g q i' j' h₁)
      (Scheme.Modules.restrictFunctorComp j' j) (Scheme.Modules.restrictFunctorComp i' i) =
    squareRestrictionIso f q (i' ≫ i) (j' ≫ j)
      (nestedSquare_comm f g q i i' j j' h₀ h₁) := by
  apply Iso.ext_inv
  apply (conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.restrictAdjunction (i' ≫ i)))
    ((Scheme.Modules.restrictAdjunction (j' ≫ j)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction q))).injective
  rw [pasteSquareIso_mate
    (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction g)
    (Scheme.Modules.pullbackPushforwardAdjunction q)
    (Scheme.Modules.restrictAdjunction j) (Scheme.Modules.restrictAdjunction j')
    (Scheme.Modules.restrictAdjunction (j' ≫ j))
    (Scheme.Modules.restrictAdjunction i) (Scheme.Modules.restrictAdjunction i')
    (Scheme.Modules.restrictAdjunction (i' ≫ i))
    _ _ _ _ (Scheme.Modules.pushforwardComp j' j) (Scheme.Modules.pushforwardComp i' i)
    (squarePushforwardIso f g i j h₀) (squarePushforwardIso g q i' j' h₁)
    (restrictFunctorComp_mate j' j) (restrictFunctorComp_mate i' i)]
  · rw [squareRestrictionIso_inv_mate, Equiv.apply_symm_apply]
    exact congrArg Iso.hom (squarePushforwardIso_comp f g q i i' j j' h₀ h₁)
  · rw [squareRestrictionIso_inv_mate, Equiv.apply_symm_apply]
  · rw [squareRestrictionIso_inv_mate, Equiv.apply_symm_apply]

/-- Restriction of an entire local O-linear arrow commutes with the genuine pullback square. -/
theorem squarePullMap_comp (M N : Y.Modules) (a : M.restrict j ⟶ N.restrict j) :
    squarePullMap f q (i' ≫ i) (j' ≫ j)
      (nestedSquare_comm f g q i i' j j' h₀ h₁) M N
      ((Scheme.Modules.restrictFunctorComp j' j).hom.app M ≫
        (Scheme.Modules.restrictFunctor j').map a ≫
          (Scheme.Modules.restrictFunctorComp j' j).inv.app N) =
    (Scheme.Modules.restrictFunctorComp i' i).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.restrictFunctor i').map (squarePullMap f g i j h₀ M N a) ≫
        (Scheme.Modules.restrictFunctorComp i' i).inv.app
          ((Scheme.Modules.pullback f).obj N) := by
  unfold squarePullMap
  rw [← squareRestrictionIso_comp f g q i i' j j' h₀ h₁]
  exact pasteSquareIso_map _ _ _ _ a

end NestedOpenSquares

/-- Reflexivity of the actual stock restriction equality iso, as an entire iso. -/
theorem restrictCongr_reflIso {A B : Scheme.{u}} (i : A ⟶ B) [IsOpenImmersion i] :
    Scheme.Modules.restrictFunctorCongr (rfl : i = i) =
      Iso.refl (Scheme.Modules.restrictFunctor i) := by
  apply Iso.ext
  apply NatTrans.ext
  funext M
  exact WP.Geometry.NativeExtWhole.restrictCongr_rfl_hom i M


section NormalizedNestedOpenSquares
variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
  (g : X₁ ⟶ Y₁) (q : X₂ ⟶ Y₂)
  (i : X₁ ⟶ X) (i' : X₂ ⟶ X₁) (j : Y₁ ⟶ Y) (j' : Y₂ ⟶ Y₁)
  [IsOpenImmersion i] [IsOpenImmersion i'] [IsOpenImmersion j] [IsOpenImmersion j']
  (h₀ : g ≫ j = i ≫ f) (h₁ : q ≫ j' = i' ≫ g)

include h₁ in
/-- Normalize only the actual composite open arrows; the whole transported map is unchanged. -/
theorem squarePullMap_comp_normalized
    (i₂ : X₂ ⟶ X) (j₂ : Y₂ ⟶ Y) [IsOpenImmersion i₂] [IsOpenImmersion j₂]
    (ei : i' ≫ i = i₂) (ej : j' ≫ j = j₂) (h₂ : q ≫ j₂ = i₂ ≫ f)
    (M N : Y.Modules) (a : M.restrict j ⟶ N.restrict j) :
    squarePullMap f q i₂ j₂ h₂ M N
      (((Scheme.Modules.restrictFunctorCongr ej.symm ≪≫
          Scheme.Modules.restrictFunctorComp j' j).hom.app M) ≫
        (Scheme.Modules.restrictFunctor j').map a ≫
          (Scheme.Modules.restrictFunctorCongr ej.symm ≪≫
            Scheme.Modules.restrictFunctorComp j' j).inv.app N) =
    (Scheme.Modules.restrictFunctorCongr ei.symm ≪≫
        Scheme.Modules.restrictFunctorComp i' i).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.restrictFunctor i').map (squarePullMap f g i j h₀ M N a) ≫
        (Scheme.Modules.restrictFunctorCongr ei.symm ≪≫
          Scheme.Modules.restrictFunctorComp i' i).inv.app
            ((Scheme.Modules.pullback f).obj N) := by
  subst i₂
  subst j₂
  simpa only [restrictCongr_reflIso, Iso.refl_trans] using
    squarePullMap_comp f g q i i' j j' h₀ h₁ M N a

end NormalizedNestedOpenSquares

/-- Actual iterated restriction, normalized to the original smaller open subscheme. -/
def nestedRestrictionIso (Y : Scheme.{u}) {U V : Y.Opens} (h : V ≤ U) :
    Scheme.Modules.restrictFunctor V.ι ≅
      Scheme.Modules.restrictFunctor U.ι ⋙ Scheme.Modules.restrictFunctor (Y.homOfLE h) :=
  Scheme.Modules.restrictFunctorCongr (Y.homOfLE_ι h).symm ≪≫
    Scheme.Modules.restrictFunctorComp (Y.homOfLE h) U.ι

theorem nestedImage_eq (Y : Scheme.{u}) {U V : Y.Opens} (h : V ≤ U)
    (W : V.toScheme.Opens) : U.ι ''ᵁ ((Y.homOfLE h) ''ᵁ W) = V.ι ''ᵁ W := by
  simpa only [Scheme.homOfLE_ι] using
    (Scheme.Hom.comp_image (Y.homOfLE h) U.ι W).symm

theorem nestedRestrictionIso_hom_app (Y : Scheme.{u}) (M : Y.Modules)
    {U V : Y.Opens} (h : V ≤ U) (W : V.toScheme.Opens) (x : Γ(M, V.ι ''ᵁ W)) :
    ((nestedRestrictionIso Y h).hom.app M).val.app (op W) x =
      M.presheaf.map (eqToHom (nestedImage_eq Y h W)).op x := by
  change ((nestedRestrictionIso Y h).hom.app M).app W x = _
  simp only [nestedRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrictFunctorCongr_hom_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  exact (M.presheaf.map_comp_apply _ _ x).symm

theorem nestedRestrictionIso_inv_app (Y : Scheme.{u}) (M : Y.Modules)
    {U V : Y.Opens} (h : V ≤ U) (W : V.toScheme.Opens)
    (x : Γ(M, U.ι ''ᵁ ((Y.homOfLE h) ''ᵁ W))) :
    ((nestedRestrictionIso Y h).inv.app M).val.app (op W) x =
      M.presheaf.map (eqToHom (nestedImage_eq Y h W).symm).op x := by
  change ((nestedRestrictionIso Y h).inv.app M).app W x = _
  simp only [nestedRestrictionIso, Iso.trans_inv, NatTrans.comp_app,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_inv_app_app]
  exact (M.presheaf.map_comp_apply _ _ x).symm

/-- Scheme-app form of the same actual over-site equivalence. -/
theorem homSectionSchemeEquiv_scheme_app (Y : Scheme.{u}) (M N : Y.Modules)
    (U : Y.Opens) (a : HomSection Y M N U) (V : U.toScheme.Opens)
    (x : Γ(M, U.ι ''ᵁ V)) :
    (homSectionSchemeEquiv Y M N U a).app V x =
      a.val.app (op (Over.mk (homOfLE (U.ι_image_le V)))) x := rfl

/-- The actual over-site restriction agrees with the genuine iterated scheme restriction. -/
theorem homSectionSchemeEquiv_restrict (Y : Scheme.{u}) (M N : Y.Modules)
    {U V : Y.Opens} (h : V ≤ U) (a : HomSection Y M N U) :
    homSectionSchemeEquiv Y M N V (restrict Y M N h a) =
      (nestedRestrictionIso Y h).hom.app M ≫
        (Scheme.Modules.restrictFunctor (Y.homOfLE h)).map
          (homSectionSchemeEquiv Y M N U a) ≫ (nestedRestrictionIso Y h).inv.app N := by
  ext W x
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    WP.Geometry.NativeExtWhole.restrictHom_app, homSectionSchemeEquiv_scheme_app,
    restrict_app]
  change a.val.app (op (Over.mk
      (homOfLE (V.ι_image_le W) ≫ homOfLE h))) x =
    ((nestedRestrictionIso Y h).inv.app N).val.app (op W)
      (a.val.app (op (Over.mk (homOfLE (U.ι_image_le ((Y.homOfLE h) ''ᵁ W)))))
        (((nestedRestrictionIso Y h).hom.app M).val.app (op W) x))
  rw [nestedRestrictionIso_hom_app, nestedRestrictionIso_inv_app]
  let A := U.ι ''ᵁ ((Y.homOfLE h) ''ᵁ W)
  let B := V.ι ''ᵁ W
  let α : A ⟶ B := eqToHom (nestedImage_eq Y h W)
  let β : B ⟶ A := eqToHom (nestedImage_eq Y h W).symm
  let A' : Over U := Over.mk (homOfLE (U.ι_image_le ((Y.homOfLE h) ''ᵁ W)))
  let B' : Over U := Over.mk (homOfLE (V.ι_image_le W) ≫ homOfLE h)
  let k : A' ⟶ B' := Over.homMk α
  have hn := PresheafOfModules.naturality_apply a.val k.op x
  change a.val.app (op A') (M.presheaf.map α.op x) =
    N.presheaf.map α.op (a.val.app (op B') x) at hn
  change a.val.app (op B') x =
    N.presheaf.map β.op (a.val.app (op A') (M.presheaf.map α.op x))
  rw [hn, ← N.presheaf.map_comp_apply]
  have he : α.op ≫ β.op = 𝟙 (op B) := Subsingleton.elim _ _
  rw [he, CategoryTheory.Functor.map_id]
  rfl

/-- The ORIGINAL two nested preimage squares commute as actual scheme maps. -/
theorem openChartMap_nested {U V : Y.Opens} (h : V ≤ U) :
    WP.Geometry.ThreeChartLineSheaf.openChartMap f V ≫ Y.homOfLE h =
      X.homOfLE (f.preimage_mono h) ≫ WP.Geometry.ThreeChartLineSheaf.openChartMap f U := by
  apply (cancel_mono U.ι).mp
  simp only [Category.assoc, Scheme.homOfLE_ι,
    WP.Geometry.ThreeChartLineSheaf.openChartMap_triangle]
  rw [← Category.assoc, Scheme.homOfLE_ι]

variable (M N : Y.Modules)

/-- Actual pullback of a local O-linear arrow, with endpoints supplied by the OLD
canonical restriction/pullback iso. There is no target frame or wanted comparison input. -/
def localPullSchemeMap (U : Y.Opens) (a : M.restrict U.ι ⟶ N.restrict U.ι) :
    ((Scheme.Modules.pullback f).obj M).restrict (f ⁻¹ᵁ U).ι ⟶
      ((Scheme.Modules.pullback f).obj N).restrict (f ⁻¹ᵁ U).ι :=
  (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).hom.app M ≫
    (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map a ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N

/-- The whole local pullback arrow commutes with the TRUE scheme restriction. -/
theorem localPullSchemeMap_restrict {U V : Y.Opens} (h : V ≤ U)
    (a : M.restrict U.ι ⟶ N.restrict U.ι) :
    localPullSchemeMap f M N V
      ((nestedRestrictionIso Y h).hom.app M ≫
        (Scheme.Modules.restrictFunctor (Y.homOfLE h)).map a ≫
          (nestedRestrictionIso Y h).inv.app N) =
    (nestedRestrictionIso X (f.preimage_mono h)).hom.app ((Scheme.Modules.pullback f).obj M) ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE (f.preimage_mono h))).map
        (localPullSchemeMap f M N U a) ≫
          (nestedRestrictionIso X (f.preimage_mono h)).inv.app
            ((Scheme.Modules.pullback f).obj N) := by
  exact squarePullMap_comp_normalized f
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f V)
    (f ⁻¹ᵁ U).ι (X.homOfLE (f.preimage_mono h)) U.ι (Y.homOfLE h)
    (WP.Geometry.ThreeChartLineSheaf.openChartMap_triangle f U) (openChartMap_nested f h)
    (f ⁻¹ᵁ V).ι V.ι (X.homOfLE_ι (f.preimage_mono h)) (Y.homOfLE_ι h)
    (WP.Geometry.ThreeChartLineSheaf.openChartMap_triangle f V) M N a

/-- The local map is constructed by the true pullback functor on the actual local arrow. -/
def localPullSection (U : Y.Opens) (a : HomSection Y M N U) :
    HomSection X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U) :=
  (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).symm
    (localPullSchemeMap f M N U (homSectionSchemeEquiv Y M N U a))

theorem localPullSection_whole (U : Y.Opens) (a : HomSection Y M N U) :
    homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U) (localPullSection f M N U a) =
      localPullSchemeMap f M N U (homSectionSchemeEquiv Y M N U a) :=
  Equiv.apply_symm_apply _ _

/-- All local pullback maps form a genuinely restriction-compatible family. -/
theorem localPullSection_restrict {U V : Y.Opens} (h : V ≤ U)
    (a : HomSection Y M N U) :
    localPullSection f M N V (restrict Y M N h a) =
      restrict X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
        (f.preimage_mono h) (localPullSection f M N U a) := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ V)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_restrict,
    homSectionSchemeEquiv_restrict, localPullSection_whole]
  exact localPullSchemeMap_restrict f M N h (homSectionSchemeEquiv Y M N U a)

theorem localPullSchemeMap_id (U : Y.Opens) :
    localPullSchemeMap f M M U (𝟙 _) = 𝟙 _ := by
  simp [localPullSchemeMap]

theorem localPullSchemeMap_comp {P : Y.Modules} (U : Y.Opens)
    (a : M.restrict U.ι ⟶ N.restrict U.ι) (b : N.restrict U.ι ⟶ P.restrict U.ι) :
    localPullSchemeMap f M P U (a ≫ b) =
      localPullSchemeMap f M N U a ≫ localPullSchemeMap f N P U b := by
  simp [localPullSchemeMap, Functor.map_comp, Category.assoc]

theorem localPullSchemeMap_add (U : Y.Opens)
    (a b : M.restrict U.ι ⟶ N.restrict U.ι) :
    localPullSchemeMap f M N U (a + b) =
      localPullSchemeMap f M N U a + localPullSchemeMap f M N U b := by
  simp only [localPullSchemeMap, Functor.map_add, Preadditive.comp_add, Preadditive.add_comp]

/-- Actual functorial pullback is f#-semilinear on every honest local O-linear map. -/
theorem localPullSection_smul (U : Y.Opens) (r : Γ(Y, U)) (a : HomSection Y M N U) :
    localPullSection f M N U (r • a) =
      f.app U r • localPullSection f M N U a := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_smul,
    homSectionSchemeEquiv_smul, localPullSection_whole]
  simp only [localPullSchemeMap, Functor.map_comp, Category.assoc]
  rw [scalarEnd_pullback, openChartMap_appTop]
  have hn := scalarEnd_naturality (f ⁻¹ᵁ U).toScheme
    ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N)
    ((f ⁻¹ᵁ U).topIso.inv (f.app U r))
  simpa only [Functor.comp_obj, Category.assoc] using
    congrArg (fun z =>
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).hom.app M ≫
        (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
          (homSectionSchemeEquiv Y M N U a) ≫ z) hn

/-- Additivity is inherited from the actual local pullback functor. -/
theorem homSectionSchemeEquiv_add (X : Scheme.{u}) (M N : X.Modules)
    (U : X.Opens) (a b : HomSection X M N U) :
    homSectionSchemeEquiv X M N U (a + b) =
      homSectionSchemeEquiv X M N U a + homSectionSchemeEquiv X M N U b := by
  ext V x
  rfl

theorem localPullSection_add (U : Y.Opens) (a b : HomSection Y M N U) :
    localPullSection f M N U (a + b) =
      localPullSection f M N U a + localPullSection f M N U b := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_add, localPullSchemeMap_add,
    homSectionSchemeEquiv_add, localPullSection_whole, localPullSection_whole]

/-- The true over-site/scheme equivalence respects ordinary pre/postcomposition. -/
theorem homSectionSchemeEquiv_mapHom (Z : Scheme.{u}) (A B : Z.Modules)
    {A' B' : Z.Modules} (a : A' ⟶ A) (b : B ⟶ B')
    (U : Z.Opens) (φ : HomSection Z A B U) :
    homSectionSchemeEquiv Z A' B' U (a.over U ≫ φ ≫ b.over U) =
      (Scheme.Modules.restrictFunctor U.ι).map a ≫
        homSectionSchemeEquiv Z A B U φ ≫ (Scheme.Modules.restrictFunctor U.ι).map b := by
  ext V x
  rfl

/-- Isomorphisms act on the independently defined genuine module Hom sheaf. -/
def homIso (Z : Scheme.{u}) {A A' B B' : Z.Modules} (a : A ≅ A') (b : B ≅ B') :
    homSheaf Z A B ≅ homSheaf Z A' B' where
  hom := mapHom Z A B a.inv b.hom
  inv := mapHom Z A' B' a.hom b.inv
  hom_inv_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let F := SheafOfModules.overFunctor Z.ringCatSheaf U.unop
    change F.map a.hom ≫ (F.map a.inv ≫ φ ≫ F.map b.hom) ≫ F.map b.inv = φ
    simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.comp_id φ
  inv_hom_id := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    let F := SheafOfModules.overFunctor Z.ringCatSheaf U.unop
    change F.map a.inv ≫ (F.map a.hom ≫ φ ≫ F.map b.inv) ≫ F.map b.hom = φ
    simp only [Category.assoc, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    exact Category.comp_id φ

/-- A genuine unit trivialization of the source evaluates the honest Hom sheaf. -/
def unitSourceIso (Z : Scheme.{u}) {A : Z.Modules}
    (a : A ≅ SheafOfModules.unit Z.ringCatSheaf) (B : Z.Modules) :
    homSheaf Z A B ≅ B := homIso Z a (Iso.refl B) ≪≫ homUnitIso Z B

/-- Naturality of the old canonical square, retained as an ENTIRE local arrow equation. -/
theorem localPullSchemeMap_naturality {M' N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N')
    (U : Y.Opens) (φ : M.restrict U.ι ⟶ N.restrict U.ι) :
    localPullSchemeMap f M' N' U
      ((Scheme.Modules.restrictFunctor U.ι).map a ≫ φ ≫
        (Scheme.Modules.restrictFunctor U.ι).map b) =
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map a) ≫
      localPullSchemeMap f M N U φ ≫
        (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map b) := by
  let κ := WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U
  have ha :
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map a) ≫
        κ.hom.app M = κ.hom.app M' ≫
          (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
            ((Scheme.Modules.restrictFunctor U.ι).map a) := κ.hom.naturality a
  have hb :
      (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
          ((Scheme.Modules.restrictFunctor U.ι).map b) ≫ κ.inv.app N' =
      κ.inv.app N ≫
        (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map ((Scheme.Modules.pullback f).map b) :=
    κ.inv.naturality b
  simp only [localPullSchemeMap, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% ha, hb]

/-- Naturality acts on the whole actual O-linear local morphism. -/
theorem localPullSection_naturality {M' N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N')
    (U : Y.Opens) (φ : HomSection Y M N U) :
    localPullSection f M' N' U (a.over U ≫ φ ≫ b.over U) =
      ((Scheme.Modules.pullback f).map a).over (f ⁻¹ᵁ U) ≫
        localPullSection f M N U φ ≫ ((Scheme.Modules.pullback f).map b).over (f ⁻¹ᵁ U) := by
  apply (homSectionSchemeEquiv X _ _ (f ⁻¹ᵁ U)).injective
  rw [localPullSection_whole, homSectionSchemeEquiv_mapHom,
    localPullSchemeMap_naturality, homSectionSchemeEquiv_mapHom, localPullSection_whole]

/-- The genuine f#-linear map of Hom sheaves, assembled from the restriction-compatible
actual pullback of every local O-linear morphism. -/
def coefficientMap : homSheaf Y M N ⟶
    (Scheme.Modules.pushforward f).obj
      (homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)) where
  val.app U := by
    let T : ModuleCat Γ(Y, U.unop) :=
      ((Scheme.Modules.pushforward f).obj
        (homSheaf X ((Scheme.Modules.pullback f).obj M)
          ((Scheme.Modules.pullback f).obj N))).val.obj U
    exact ModuleCat.ofHom (Y := T)
      { toFun := localPullSection f M N U.unop
        map_add' := localPullSection_add f M N U.unop
        map_smul' := by
          intro r a
          change Γ(Y, U.unop) at r
          change HomSection Y M N U.unop at a
          exact localPullSection_smul f M N U.unop r a }
  val.naturality := by
    intro U V g
    ext a
    exact localPullSection_restrict f M N g.unop.le a

/-- The canonical Hom pullback comparison is the ACTUAL adjoint of the true coefficient map.
No isomorphy, flatness, frame, or cocycle is supplied to this construction. -/
def comparison :
    (Scheme.Modules.pullback f).obj (homSheaf Y M N) ⟶
      homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm (coefficientMap f M N)

/-- Whole-object adjunction equation for the independently constructed comparison. -/
theorem comparison_adjunction :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _ (comparison f M N) =
      coefficientMap f M N := Equiv.apply_symm_apply _ _

@[simp] theorem coefficientMap_app (U : Y.Opens) (a : HomSection Y M N U) :
    (coefficientMap f M N).val.app (op U) a = localPullSection f M N U a := rfl

/-- The entire coefficient sheaf morphism is natural in both module arguments. -/
theorem coefficientMap_naturality {M' N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N') :
    mapHom Y M N a b ≫ coefficientMap f M' N' =
      coefficientMap f M N ≫ (Scheme.Modules.pushforward f).map
        (mapHom X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
          ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b)) := by
  ext U φ
  exact localPullSection_naturality f M N a b U φ

/-- The canonical Hom pullback comparison is natural, BEFORE any rank-one isomorphy theorem. -/
theorem comparison_naturality {M' N' : Y.Modules} (a : M' ⟶ M) (b : N ⟶ N') :
    (Scheme.Modules.pullback f).map (mapHom Y M N a b) ≫ comparison f M' N' =
      comparison f M N ≫
        mapHom X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N)
          ((Scheme.Modules.pullback f).map a) ((Scheme.Modules.pullback f).map b) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    comparison_adjunction, comparison_adjunction]
  exact coefficientMap_naturality f M N a b

/-- Generic-universe component of the canonical unit coefficient morphism. -/
theorem unitCoefficient_app {A B : Scheme.{u}} (g : A ⟶ B) (U : B.Opens)
    (r : Γ(B, U)) :
    Scheme.Modules.Hom.app
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) U r = g.app U r := rfl

/-- The original preimage square has the exact physical image of every chart subopen. -/
theorem chartPreimageImage_eq (U : Y.Opens) (V : U.toScheme.Opens) :
    (f ⁻¹ᵁ U).ι ''ᵁ (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V) =
      f ⁻¹ᵁ (U.ι ''ᵁ V) := by
  change (f ⁻¹ᵁ U).ι ''ᵁ (f.resLE U (f ⁻¹ᵁ U) le_rfl ⁻¹ᵁ V) = _
  rw [Scheme.Hom.resLE_preimage,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr (f.preimage_mono (U.ι_image_le V))

/-- Component formula for an arbitrary genuine coefficient morphism, BEFORE unit specialization. -/
theorem restrictedCoefficient_app (P : X.Modules)
    (θ : M ⟶ (Scheme.Modules.pushforward f).obj P)
    (U : Y.Opens) (V : U.toScheme.Opens) (x : Γ(M, U.ι ''ᵁ V)) :
    (WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U M P θ).app V x =
      P.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op (θ.app (U.ι ''ᵁ V) x) := by
  simp only [WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient,
    Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app,
    WP.Geometry.NativeExtWhole.restrictHom_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_counit_app_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    WP.Geometry.ThreeChartLineSheaf.openPushforwardIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app,
    Scheme.Modules.pushforwardCongr_hom_app_app, ConcreteCategory.comp_apply,
    Category.comp_id, Scheme.Modules.pushforward_obj_presheaf_map,
    Scheme.Modules.restrict_map]
  change P.presheaf.map _
      (P.presheaf.map _ (P.presheaf.map _ (θ.app (U.ι ''ᵁ V) x))) = _
  rw [← P.presheaf.map_comp_apply, ← P.presheaf.map_comp_apply]
  rfl

/-- Actual unit restriction on an open subscheme, kept as a small normalization lemma. -/
theorem unitRestriction_app (Z : Scheme.{u}) (U : Z.Opens) (V : U.toScheme.Opens)
    (r : Γ(Z, U.ι ''ᵁ V)) :
    Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).hom V r = r := by
  calc
    _ = (U.ι.appIso V).hom r := WP.Geometry.NativeExtWhole.restrictUnit_hom_app U.ι V r
    _ = r := by rw [Scheme.Opens.ι_appIso]; rfl

/-- Specialize the already proved arbitrary coefficient formula without unfolding its adjunction. -/
theorem unitRestrictedCoefficient_app (U : Y.Opens) (V : U.toScheme.Opens)
    (r : Γ(Y, U.ι ''ᵁ V)) :
    (WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U
        (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)).app V r =
      X.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
        (f.app (U.ι ''ᵁ V) r) :=
  restrictedCoefficient_app f (M := SheafOfModules.unit Y.ringCatSheaf)
    (SheafOfModules.unit X.ringCatSheaf)
    (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) U V r

/-- The same normalization for the actual restricted structure-sheaf morphism. -/
theorem unitOpenChart_app (U : Y.Opens) (V : U.toScheme.Opens) (r : Γ(Y, U.ι ''ᵁ V)) :
    X.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
        (f.app (U.ι ''ᵁ V) r) =
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).app V r := by
  have h := f.resLE_appLE (U := U) (V := f ⁻¹ᵁ U) le_rfl V
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V) le_rfl
  change (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).appLE V
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V) le_rfl =
    f.appLE (U.ι ''ᵁ V)
      ((f ⁻¹ᵁ U).ι ''ᵁ (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V)) _ at h
  rw [Scheme.Hom.appLE_eq_app] at h
  exact (ConcreteCategory.congr_hom h r).symm

/-- Module morphisms are determined by all their ACTUAL section maps.
The abstract proof keeps concrete module constructions out of the extensionality kernel term. -/
theorem schemeHom_ext_apply {Z : Scheme.{u}} {A B : Z.Modules} {a b : A ⟶ B}
    (h : ∀ (U : Z.Opens) (x : Γ(A, U)), a.app U x = b.app U x) : a = b := by
  ext U x
  exact h U x

/-- Actual composition on section maps, proved with the module objects still abstract. -/
theorem schemeHom_comp_apply {Z : Scheme.{u}} {A B C : Z.Modules}
    (a : A ⟶ B) (b : B ⟶ C) (U : Z.Opens) (x : Γ(A, U)) :
    (a ≫ b).app U x = b.app U (a.app U x) := rfl

/-- Actual pushforward on section maps, with no concrete module construction unfolded. -/
theorem schemeHom_pushforward_apply {Z T : Scheme.{u}} (g : Z ⟶ T) {A B : Z.Modules}
    (a : A ⟶ B) (U : T.Opens) (x : Γ(A, g ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward g).map a).app U x = a.app (g ⁻¹ᵁ U) x := rfl

/-- The complete pointwise unit square; this supplies the WHOLE sheaf-map equation below. -/
theorem restrictedCoefficient_unit_app (U : Y.Opens) (V : U.toScheme.Opens)
    (r : Γ(Y, U.ι ''ᵁ V)) :
    Scheme.Modules.Hom.app
      (WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U
          (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
          (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
          (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom) V r =
    Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictUnitIso U.ι).hom ≫
        SheafOfModules.unitToPushforwardObjUnit
          (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).toRingCatSheafHom) V r := by
  let g := WP.Geometry.ThreeChartLineSheaf.openChartMap f U
  let c := WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U
    (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
    (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  calc
    _ = Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom
        (g ⁻¹ᵁ V) (c.app V r) :=
      (schemeHom_comp_apply c
        ((Scheme.Modules.pushforward g).map
          (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom) V r).trans
        (schemeHom_pushforward_apply g
          (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom V (c.app V r))
    _ = c.app V r := unitRestriction_app X (f ⁻¹ᵁ U) _ _
    _ = X.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
        (f.app (U.ι ''ᵁ V) r) := unitRestrictedCoefficient_app f U V r
    _ = g.app V r := unitOpenChart_app f U V r
    _ = Scheme.Modules.Hom.app
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) V
        (Scheme.Modules.Hom.app (Scheme.Modules.restrictUnitIso U.ι).hom V r) := by
      have h := congrArg (fun z => Scheme.Modules.Hom.app
        (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) V z)
        (unitRestriction_app Y U V r)
      exact ((h.trans (unitCoefficient_app g V r))).symm
    _ = _ := (schemeHom_comp_apply (Scheme.Modules.restrictUnitIso U.ι).hom
      (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom) V r).symm


/-- The coefficient of the genuine unit map is compatible with the original open square. -/
theorem restrictedCoefficient_unit (U : Y.Opens) :
    WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U
        (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom =
    (Scheme.Modules.restrictUnitIso U.ι).hom ≫
      SheafOfModules.unitToPushforwardObjUnit
        (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).toRingCatSheafHom := by
  apply schemeHom_ext_apply
  intro V r
  exact restrictedCoefficient_unit_app f U V r

/-- The original canonical restriction/pullback comparison respects the actual unit map. -/
theorem restrictionPullback_unit (U : Y.Opens) :
    (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app
        (SheafOfModules.unit Y.ringCatSheaf) ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
        (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) ≫
          (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom =
    (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (Scheme.Modules.restrictUnitIso U.ι).hom ≫
      SheafOfModules.pullbackObjUnitToUnit
        (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).toRingCatSheafHom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _).injective
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  have hg : (Scheme.Modules.pullbackPushforwardAdjunction
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit
        (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).toRingCatSheafHom) =
    SheafOfModules.unitToPushforwardObjUnit
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U).toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  have hk := WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso_adjunction f U
    (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit X.ringCatSheaf)
    (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
  change (Scheme.Modules.pullbackPushforwardAdjunction
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _
      ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app
          (SheafOfModules.unit Y.ringCatSheaf) ≫
        (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
          (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)) = _ at hk
  exact (congrArg (fun z => z ≫
    (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
      (Scheme.Modules.restrictUnitIso (f ⁻¹ᵁ U).ι).hom) hk).trans
        ((restrictedCoefficient_unit f U).trans
          (congrArg (fun z => (Scheme.Modules.restrictUnitIso U.ι).hom ≫ z) hg).symm)


end WP.Geometry.ModuleHomSheaf.Pullback
