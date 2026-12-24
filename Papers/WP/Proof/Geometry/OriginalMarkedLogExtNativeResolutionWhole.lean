import Papers.WP.Proof.Geometry.OriginalMarkedLogExtUnitWholeSquare

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.OriginalMarkedCartier WP.Geometry.ConicNativeExt
open WP.Geometry.OriginalExtAmbientTwist WP.Geometry.OriginalMarkedLogExt
open WP.Geometry.OriginalMarkedNativeWhole WP.Geometry.OriginalMarkedNativeNormalization
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.LineFrame WP.Geometry.ModuleHomSheaf.Gluing
namespace WP.Geometry.OriginalMarkedNativeNormalization.NativeSquareCoherence
universe u

/-- The stock restriction/pullback iso is the actual adjunction-uniqueness iso. -/
theorem restrictPullback_inv_mate {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] :
    conjugateEquiv (Scheme.Modules.restrictAdjunction i)
      (Scheme.Modules.pullbackPushforwardAdjunction i)
      (Scheme.Modules.restrictFunctorIsoPullback i).inv =
      𝟙 (Scheme.Modules.pushforward i) := by
  simp only [Scheme.Modules.restrictFunctorIsoPullback, Adjunction.leftAdjointUniq,
    Iso.symm_inv, conjugateIsoEquiv_symm_apply_hom, Iso.refl_hom, Equiv.apply_symm_apply]

/-- Its entire inverse mate also fixes the original identity pushforward. -/
theorem restrictPullback_hom_mate {X Y : Scheme.{u}} (i : X ⟶ Y) [IsOpenImmersion i] :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction i)
      (Scheme.Modules.restrictAdjunction i)
      (Scheme.Modules.restrictFunctorIsoPullback i).hom =
      𝟙 (Scheme.Modules.pushforward i) :=
  conjugate_inverse (Scheme.Modules.restrictAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction i)
    (Scheme.Modules.restrictFunctorIsoPullback i).symm (Iso.refl _)
    (restrictPullback_inv_mate i)

/-- Equality transport of actual inverse-image functors has its original pushforward mate. -/
theorem pullbackCongr_inv_mate {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
      (Scheme.Modules.pullbackPushforwardAdjunction g) (Scheme.Modules.pullbackCongr h).inv =
      (Scheme.Modules.pushforwardCongr h).hom := by
  subst g
  change conjugateEquiv (Scheme.Modules.pullbackPushforwardAdjunction f)
    (Scheme.Modules.pullbackPushforwardAdjunction f) (𝟙 _) = _
  rw [conjugateEquiv_id]
  ext M U x
  change x = M.presheaf.map (𝟙 _) x
  simp

/-- Exact conjugation of five whole natural transformations, with all adjunctions explicit. -/
theorem conjugate_chain5 {C D : Type*} [Category* C] [Category* D]
    {F₀ F₁ F₂ F₃ F₄ F₅ : C ⥤ D} {G₀ G₁ G₂ G₃ G₄ G₅ : D ⥤ C}
    (a₀ : F₀ ⊣ G₀) (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a₃ : F₃ ⊣ G₃)
    (a₄ : F₄ ⊣ G₄) (a₅ : F₅ ⊣ G₅)
    (t₁ : F₀ ⟶ F₁) (t₂ : F₁ ⟶ F₂) (t₃ : F₂ ⟶ F₃)
    (t₄ : F₃ ⟶ F₄) (t₅ : F₄ ⟶ F₅) :
    conjugateEquiv a₅ a₀ ((((t₁ ≫ t₂) ≫ t₃) ≫ t₄) ≫ t₅) =
      conjugateEquiv a₅ a₄ t₅ ≫ conjugateEquiv a₄ a₃ t₄ ≫
        conjugateEquiv a₃ a₂ t₃ ≫ conjugateEquiv a₂ a₁ t₂ ≫ conjugateEquiv a₁ a₀ t₁ := by
  rw [← conjugateEquiv_comp a₅ a₄ a₀, ← conjugateEquiv_comp a₄ a₃ a₀,
    ← conjugateEquiv_comp a₃ a₂ a₀, ← conjugateEquiv_comp a₂ a₁ a₀]

variable {X Y X' Y' : Scheme.{u}} (f : X ⟶ Y) (g : X' ⟶ Y')
    (i : X' ⟶ X) (j : Y' ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : g ≫ j = i ≫ f)

/-- The unchanged stock pullbackComp/restriction composite on an actual commuting square. -/
def stockSquareIso :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.restrictFunctor i ≅
      Scheme.Modules.restrictFunctor j ⋙ Scheme.Modules.pullback g :=
  Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
    (Scheme.Modules.restrictFunctorIsoPullback i) ≪≫
    Scheme.Modules.pullbackComp i f ≪≫ Scheme.Modules.pullbackCongr h.symm ≪≫
      (Scheme.Modules.pullbackComp g j).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm
          (Scheme.Modules.pullback g)

/-- The actual stock inverse composite has the same ORIGINAL pushforward mate. -/
theorem stockSquareIso_inv_mate :
    conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction i))
      ((Scheme.Modules.restrictAdjunction j).comp (Scheme.Modules.pullbackPushforwardAdjunction g))
      (stockSquareIso f g i j h).inv = (squarePushforwardIso f g i j h).hom := by
  let a0 := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.restrictAdjunction i)
  let a1 := (Scheme.Modules.pullbackPushforwardAdjunction f).comp
    (Scheme.Modules.pullbackPushforwardAdjunction i)
  let a2 := Scheme.Modules.pullbackPushforwardAdjunction (i ≫ f)
  let a3 := Scheme.Modules.pullbackPushforwardAdjunction (g ≫ j)
  let a4 := (Scheme.Modules.pullbackPushforwardAdjunction j).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let a5 := (Scheme.Modules.restrictAdjunction j).comp
    (Scheme.Modules.pullbackPushforwardAdjunction g)
  let e1 := Functor.isoWhiskerLeft (Scheme.Modules.pullback f)
    (Scheme.Modules.restrictFunctorIsoPullback i)
  let e2 := Scheme.Modules.pullbackComp i f
  let e3 := Scheme.Modules.pullbackCongr h.symm
  let e4 := (Scheme.Modules.pullbackComp g j).symm
  let e5 := Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).symm
    (Scheme.Modules.pullback g)
  have h1 : conjugateEquiv a0 a1 e1.inv = 𝟙 _ := by
    change conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction i))
      ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
        (Scheme.Modules.pullbackPushforwardAdjunction i))
      (Functor.whiskerLeft (Scheme.Modules.pullback f)
        (Scheme.Modules.restrictFunctorIsoPullback i).inv) = _
    rw [conjugateEquiv_whiskerLeft, restrictPullback_inv_mate]
    simp
  have h2 : conjugateEquiv a1 a2 e2.inv = (Scheme.Modules.pushforwardComp i f).hom :=
    Scheme.Modules.conjugateEquiv_pullbackComp_inv i f
  have h3 : conjugateEquiv a2 a3 e3.inv = (Scheme.Modules.pushforwardCongr h.symm).hom :=
    pullbackCongr_inv_mate h.symm
  have h4 : conjugateEquiv a3 a4 e4.inv = (Scheme.Modules.pushforwardComp g j).inv :=
    conjugate_inverse a4 a3 (Scheme.Modules.pullbackComp g j).symm
      (Scheme.Modules.pushforwardComp g j) (Scheme.Modules.conjugateEquiv_pullbackComp_inv g j)
  have h5 : conjugateEquiv a4 a5 e5.inv = 𝟙 _ := by
    change conjugateEquiv
      ((Scheme.Modules.pullbackPushforwardAdjunction j).comp
        (Scheme.Modules.pullbackPushforwardAdjunction g))
      ((Scheme.Modules.restrictAdjunction j).comp (Scheme.Modules.pullbackPushforwardAdjunction g))
      (Functor.whiskerRight (Scheme.Modules.restrictFunctorIsoPullback j).hom
        (Scheme.Modules.pullback g)) = _
    rw [conjugateEquiv_whiskerRight, restrictPullback_hom_mate]
    simp
  calc
    _ = conjugateEquiv a0 a5 ((((e5.inv ≫ e4.inv) ≫ e3.inv) ≫ e2.inv) ≫ e1.inv) := by
      simp only [stockSquareIso, a0, a5, e1, e2, e3, e4, e5, Iso.trans_inv, Category.assoc]
    _ = conjugateEquiv a0 a1 e1.inv ≫ conjugateEquiv a1 a2 e2.inv ≫
        conjugateEquiv a2 a3 e3.inv ≫ conjugateEquiv a3 a4 e4.inv ≫
          conjugateEquiv a4 a5 e5.inv :=
      conjugate_chain5 a5 a4 a3 a2 a1 a0 e5.inv e4.inv e3.inv e2.inv e1.inv
    _ = _ := by
      rw [h1, h2, h3, h4, h5]
      simp only [squarePushforwardIso, Iso.trans_hom, Iso.symm_hom,
        Category.id_comp, Category.comp_id]

/-- Thus the TRUE stock native-chart composite equals the original canonical square comparison. -/
theorem stockSquareIso_eq_canonical : stockSquareIso f g i j h =
    squareRestrictionIso f g i j h := by
  apply Iso.ext_inv
  apply (conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp (Scheme.Modules.restrictAdjunction i))
    ((Scheme.Modules.restrictAdjunction j).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g))).injective
  rw [squareRestrictionIso_inv_mate, Equiv.apply_symm_apply]
  exact stockSquareIso_inv_mate f g i j h

/-- The true canonical square acts by the same original stock whole composite. -/
theorem squarePullMap_eq_stock (M N : Y.Modules) (a : M.restrict j ⟶ N.restrict j) :
    squarePullMap f g i j h M N a =
      ((stockSquareIso f g i j h).app M).hom ≫ (Scheme.Modules.pullback g).map a ≫
        ((stockSquareIso f g i j h).app N).inv := by
  rw [stockSquareIso_eq_canonical]
  rfl

section NativeCoefficientTransport
variable {X₁ X₂ Y₁ Y₂ : Scheme.{u}}
    (f₀ : X ⟶ Y) (g₀ : X₁ ⟶ Y₁) (q : X₂ ⟶ Y₂)
    (u₀ : X₁ ⟶ X) (u₁ : X₂ ⟶ X₁) (v₀ : Y₁ ⟶ Y) (v₁ : Y₂ ⟶ Y₁)
    [IsOpenImmersion u₀] [IsOpenImmersion u₁]
    [IsOpenImmersion v₀] [IsOpenImmersion v₁]
    (h₀ : g₀ ≫ v₀ = u₀ ≫ f₀) (h₁ : q ≫ v₁ = u₁ ≫ g₀)
    (u₂ : X₂ ⟶ X) (v₂ : Y₂ ⟶ Y) [IsOpenImmersion u₂] [IsOpenImmersion v₂]
    (eu : u₁ ≫ u₀ = u₂) (ev : v₁ ≫ v₀ = v₂) (h₂ : q ≫ v₂ = u₂ ≫ f₀)

include h₁ in
/-- Whole coefficient transport through two REAL commuting open squares, with modules abstract. -/
theorem canonical_nativeCoefficientTransport (M N : Y.Modules) (P : X.Modules)
    (Φ : (Scheme.Modules.pullback f₀).obj M ⟶ P)
    (a : M.restrict v₀ ≅ N.restrict v₀)
    (b : P.restrict u₀ ≅ ((Scheme.Modules.pullback f₀).obj N).restrict u₀)
    (hΦ : (Scheme.Modules.restrictFunctor u₀).map Φ ≫ b.hom =
      squarePullMap f₀ g₀ u₀ v₀ h₀ M N a.hom) :
    (Scheme.Modules.restrictFunctor u₂).map Φ ≫
      ((Scheme.Modules.restrictFunctorCongr eu.symm ≪≫
        Scheme.Modules.restrictFunctorComp u₁ u₀).app P).hom ≫
      (Scheme.Modules.restrictFunctor u₁).map b.hom ≫
      ((Scheme.Modules.restrictFunctorCongr eu.symm ≪≫
        Scheme.Modules.restrictFunctorComp u₁ u₀).app
          ((Scheme.Modules.pullback f₀).obj N)).inv =
    squarePullMap f₀ q u₂ v₂ h₂ M N
      (((Scheme.Modules.restrictFunctorCongr ev.symm ≪≫
          Scheme.Modules.restrictFunctorComp v₁ v₀).app M).hom ≫
        (Scheme.Modules.restrictFunctor v₁).map a.hom ≫
        ((Scheme.Modules.restrictFunctorCongr ev.symm ≪≫
          Scheme.Modules.restrictFunctorComp v₁ v₀).app N).inv) := by
  let κ := Scheme.Modules.restrictFunctorCongr eu.symm ≪≫
    Scheme.Modules.restrictFunctorComp u₁ u₀
  let c := squarePullMap f₀ g₀ u₀ v₀ h₀ M N a.hom
  have ht := whiskered_frame_naturality κ Φ c b.hom hΦ
    (κ.app ((Scheme.Modules.pullback f₀).obj N)).inv
  have hp := squarePullMap_comp_normalized f₀ g₀ q u₀ u₁ v₀ v₁ h₀ h₁
    u₂ v₂ eu ev h₂ M N a.hom
  exact ht.trans hp.symm

end NativeCoefficientTransport

/-- Conjugating a local coefficient and then its atlas is the whole composite frame atlas. -/
theorem coefficient_atlas_comp {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {F : C ⥤ E} {G : C ⥤ D} {H : D ⥤ E} (κ : F ≅ G ⋙ H)
    {A B : C} {U : D} {V : E} (a : G.obj A ≅ G.obj B) (b : G.obj B ≅ U)
    (t : H.obj U ≅ V) :
    (κ.app A ≪≫ H.mapIso a ≪≫ (κ.app B).symm) ≪≫
      (κ.app B ≪≫ H.mapIso b ≪≫ t) = κ.app A ≪≫ H.mapIso (a ≪≫ b) ≪≫ t := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Pasting the real coefficient square and ORIGINAL resolution map cancels one actual iso. -/
theorem coefficient_resolution_paste {C D : Type*} [Category* C] [Category* D]
    (T : C ⥤ D) {M N P : C} {A B E Z : D}
    (u : A ⟶ B) (c : B ⟶ E) (d : E ⟶ Z) (k : A ≅ T.obj M) (l : E ≅ T.obj N)
    (a : M ⟶ N) (b : N ⟶ P) (χ : T.obj P ⟶ Z)
    (hu : u ≫ c = k.hom ≫ T.map a ≫ l.inv)
    (hd : d = l.hom ≫ T.map b ≫ χ) :
    u ≫ c ≫ d = k.hom ≫ T.map (a ≫ b) ≫ χ := by
  calc
    _ = (u ≫ c) ≫ d := (Category.assoc _ _ _).symm
    _ = (k.hom ≫ T.map a ≫ l.inv) ≫ (l.hom ≫ T.map b ≫ χ) :=
      congrArg₂ (fun x y => x ≫ y) hu hd
    _ = k.hom ≫ T.map a ≫ T.map b ≫ χ := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]

/-- Whole base-change squares preserve composition with a proved original global map. -/
theorem compose_basechange_whole {C D E F : Type*}
    [Category* C] [Category* D] [Category* E] [Category* F]
    (Q : C ⥤ D) (R : D ⥤ E) (S : C ⥤ F) (T : F ⥤ E) (κ : Q ⋙ R ≅ S ⋙ T)
    {M N : C} {P : D} {U : F} {V : E}
    (σ : M ⟶ N) (β : Q.obj N ⟶ P) (a : S.obj M ⟶ U) (b : S.obj N ⟶ U)
    (d : R.obj P ⟶ V) (χ : T.obj U ⟶ V)
    (hσ : S.map σ ≫ b = a) (hβ : R.map β ≫ d = (κ.app N).hom ≫ T.map b ≫ χ) :
    R.map (Q.map σ ≫ β) ≫ d = (κ.app M).hom ≫ T.map a ≫ χ := by
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hβ]
  have hk : R.map (Q.map σ) ≫ (κ.app N).hom =
      (κ.app M).hom ≫ T.map (S.map σ) := κ.hom.naturality σ
  calc
    _ = (R.map (Q.map σ) ≫ (κ.app N).hom) ≫ T.map b ≫ χ := by
      simp only [Category.assoc]
    _ = ((κ.app M).hom ≫ T.map (S.map σ)) ≫ T.map b ≫ χ :=
      congrArg (fun t => t ≫ T.map b ≫ χ) hk
    _ = (κ.app M).hom ≫ T.map (S.map σ ≫ b) ≫ χ := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [Category.assoc]
    _ = _ := congrArg (fun t => (κ.app M).hom ≫ T.map t ≫ χ) hσ

end WP.Geometry.OriginalMarkedNativeNormalization.NativeSquareCoherence

namespace WP.Geometry.OriginalMarkedNativeNormalization
open NativeSquareCoherence
variable (K L : Type) [Field K] [Field L] (ρ : Polynomial K →+* L)
    (hc : GeneralFieldFibre.scalarValue K L ρ ≠ 1)

/-- The unchanged original field Spec chart is the actual original preimage open. -/
def fieldNativeAtlasOpenIso (i : Fin 3) :
    Spec (fieldNativeRing K L ρ i) ≅ (MarkedKernelBaseChange.fieldOpen K L ρ hc i).toScheme :=
  IsOpenImmersion.isoOfRangeEq (fieldNativeChart K L ρ i)
    (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι (by
      rw [Scheme.Opens.range_ι]
      exact congrArg (fun U : (MarkedKernelBaseChange.Fibre K L ρ).Opens =>
        (U : Set (MarkedKernelBaseChange.Fibre K L ρ)))
        ((ConicNativeExt.fieldNativeChart_range K L ρ i).trans
          (MarkedKernelBaseChange.fieldFamilyChart_eq K L ρ hc i).symm))

/-- The field chart triangle is the actual original map, with no chosen homeomorphism. -/
theorem fieldNativeAtlasOpenIso_triangle (i : Fin 3) :
    (fieldNativeAtlasOpenIso K L ρ hc i).hom ≫
      (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι = fieldNativeChart K L ρ i :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Actual restriction to the original independent field chart, through its real open iso. -/
def fieldNativeRestrictionKappa (i : Fin 3) :
    Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i) ≅
      Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι ⋙
        Scheme.Modules.restrictFunctor (fieldNativeAtlasOpenIso K L ρ hc i).hom :=
  Scheme.Modules.restrictFunctorCongr (fieldNativeAtlasOpenIso_triangle K L ρ hc i).symm ≪≫
    Scheme.Modules.restrictFunctorComp (fieldNativeAtlasOpenIso K L ρ hc i).hom
      (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι

/-- The original native base-change maps form a TRUE square between the actual open isos. -/
theorem nativeOpenSquare (i : Fin 3) :
    Spec.map (fieldNativeBaseMap K L ρ hc i) ≫ (nativeAtlasOpenIso K i).hom =
      (fieldNativeAtlasOpenIso K L ρ hc i).hom ≫
        MarkedKernelBaseChange.markedOpenMap K L ρ hc i := by
  apply (cancel_mono (familyChart K i).ι).mp
  calc
    _ = Spec.map (fieldNativeBaseMap K L ρ hc i) ≫ nativeChart K i := by
      rw [Category.assoc, nativeAtlasOpenIso_triangle]
    _ = fieldNativeChart K L ρ i ≫ MarkedKernelBaseChange.actualFieldMap K L ρ hc :=
      (fieldNativeBaseMap_original K L ρ hc i).symm
    _ = ((fieldNativeAtlasOpenIso K L ρ hc i).hom ≫
        (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι) ≫
        MarkedKernelBaseChange.actualFieldMap K L ρ hc :=
      congrArg (fun t => t ≫ MarkedKernelBaseChange.actualFieldMap K L ρ hc)
        (fieldNativeAtlasOpenIso_triangle K L ρ hc i).symm
    _ = _ := by
      rw [Category.assoc, ← ThreeChartLineSheaf.openChartMap_triangle]
      exact (Category.assoc _ _ _).symm

/-- The original native pullback/restriction comparison is a true natural iso for ALL modules. -/
def nativeStockKappa (i : Fin 3) :
    Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc) ⋙
      Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i) ≅
    Scheme.Modules.restrictFunctor (nativeChart K i) ⋙
      Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i)) :=
  stockSquareIso (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
    (Spec.map (fieldNativeBaseMap K L ρ hc i)) (fieldNativeChart K L ρ i) (nativeChart K i)
    (fieldNativeBaseMap_original K L ρ hc i).symm

/-- Its W component is exactly the OLD actual stock native kappa, not a new comparison. -/
theorem nativeStockKappa_W_eq_original (i : Fin 3) :
    (nativeStockKappa K L ρ hc i).app (extMatchingKernel K) =
      NativeExtWhole.actualFibreChartKappa K L ρ hc i := by
  apply Iso.ext
  rfl

/-- Genuine local Cartier evaluation from the family log Hom to original native W. -/
def familyNativeLogCoefficient (i : Fin 3) :
    (logExt K).restrict (nativeChart K i) ≅ (extMatchingKernel K).restrict (nativeChart K i) :=
  (nativeRestrictionKappa K i).app (logExt K) ≪≫
    (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).mapIso
      (familyHomSchemeFrame K i) ≪≫ ((nativeRestrictionKappa K i).app (extMatchingKernel K)).symm

/-- INDEPENDENT field Cartier evaluation: actual field ideal frame and original actual fibre W.
It does not use the canonical Hom comparison or the positive-log map. -/
def fieldNativeLogCoefficient (i : Fin 3) :
    (pulledFieldLogExt K L ρ hc).restrict (fieldNativeChart K L ρ i) ≅
      (actualFibreExtLine K L ρ hc).restrict (fieldNativeChart K L ρ i) :=
  (fieldNativeRestrictionKappa K L ρ hc i).app (pulledFieldLogExt K L ρ hc) ≪≫
    (Scheme.Modules.restrictFunctor (fieldNativeAtlasOpenIso K L ρ hc i).hom).mapIso
      (fieldHomSchemeFrame K L ρ hc i) ≪≫
        ((fieldNativeRestrictionKappa K L ρ hc i).app (actualFibreExtLine K L ρ hc)).symm

/-- The original canonical Hom/ideal map is the actual pulled local Cartier coefficient. -/
theorem fieldOpenCoefficient_square (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι).map
      (fieldLogComparisonIso K L ρ hc).hom ≫ (fieldHomSchemeFrame K L ρ hc i).hom =
    squarePullMap (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
      (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
      (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι (familyChart K i).ι
      (ThreeChartLineSheaf.openChartMap_triangle
        (MarkedKernelBaseChange.actualFieldMap K L ρ hc) (familyChart K i))
      (logExt K) (extMatchingKernel K) (familyHomSchemeFrame K i).hom := by
  let f := MarkedKernelBaseChange.actualFieldMap K L ρ hc
  let U := familyChart K i
  let F := Scheme.Modules.pullback (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
  let R := Scheme.Modules.restrictFunctor (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι
  let κ := ThreeChartLineSheaf.restrictPullbackIso f U
  change R.map (fieldLogComparisonIso K L ρ hc).hom ≫
    (fieldHomSchemeFrame K L ρ hc i).hom =
    κ.hom.app (logExt K) ≫ F.map (familyHomSchemeFrame K i).hom ≫ κ.inv.app (extMatchingKernel K)
  apply (cancel_epi (κ.inv.app (logExt K))).mp
  calc
    _ = F.map (familyHomSchemeFrame K i).hom ≫ κ.inv.app (extMatchingKernel K) :=
      fieldLogComparison_wholeSquare K L ρ hc i
    _ = _ := ((κ.app (logExt K)).inv_hom_id_assoc _).symm

/-- The ORIGINAL native maps transport the true canonical log Hom/ideal map as a whole arrow. -/
theorem fieldLogComparison_nativeCoefficient_whole (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i)).map
      (fieldLogComparisonIso K L ρ hc).hom ≫ (fieldNativeLogCoefficient K L ρ hc i).hom =
    ((nativeStockKappa K L ρ hc i).app (logExt K)).hom ≫
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
        (familyNativeLogCoefficient K i).hom ≫
      ((nativeStockKappa K L ρ hc i).app (extMatchingKernel K)).inv := by
  have h := canonical_nativeCoefficientTransport
    (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
    (MarkedKernelBaseChange.markedOpenMap K L ρ hc i)
    (Spec.map (fieldNativeBaseMap K L ρ hc i))
    (MarkedKernelBaseChange.fieldOpen K L ρ hc i).ι
    (fieldNativeAtlasOpenIso K L ρ hc i).hom (familyChart K i).ι
    (nativeAtlasOpenIso K i).hom
    (ThreeChartLineSheaf.openChartMap_triangle
      (MarkedKernelBaseChange.actualFieldMap K L ρ hc) (familyChart K i))
    (nativeOpenSquare K L ρ hc i) (fieldNativeChart K L ρ i) (nativeChart K i)
    (fieldNativeAtlasOpenIso_triangle K L ρ hc i) (nativeAtlasOpenIso_triangle K i)
    (fieldNativeBaseMap_original K L ρ hc i).symm
    (logExt K) (extMatchingKernel K) (pulledFieldLogExt K L ρ hc)
    (fieldLogComparisonIso K L ρ hc).hom (familyHomSchemeFrame K i)
    (fieldHomSchemeFrame K L ρ hc i) (fieldOpenCoefficient_square K L ρ hc i)
  have hp := squarePullMap_eq_stock
    (MarkedKernelBaseChange.actualFieldMap K L ρ hc)
    (Spec.map (fieldNativeBaseMap K L ρ hc i)) (fieldNativeChart K L ρ i) (nativeChart K i)
    (fieldNativeBaseMap_original K L ρ hc i).symm (logExt K) (extMatchingKernel K)
    (familyNativeLogCoefficient K i).hom
  simpa only [actualFibreExtLine, MarkedKernelBaseChange.actualFieldMap,
    familyNativeLogCoefficient, fieldNativeLogCoefficient, nativeStockKappa,
    nativeRestrictionKappa, fieldNativeRestrictionKappa, Iso.trans_hom,
    CategoryTheory.Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, Category.assoc] using
      h.trans hp

/-- The actual family log coefficient followed by the unchanged original native beta. -/
def familyNativeLogAtlasIso (i : Fin 3) :
    (logExt K).restrict (nativeChart K i) ≅ familyTildeExt K i :=
  familyNativeLogCoefficient K i ≪≫ nativeAtlasExtIso K i

/-- The INDEPENDENT actual field log coefficient followed by the OLD actual field beta. -/
def fieldNativeLogAtlasIso (i : Fin 3) :
    (pulledFieldLogExt K L ρ hc).restrict (fieldNativeChart K L ρ i) ≅ fieldTildeExt K L ρ i :=
  fieldNativeLogCoefficient K L ρ hc i ≪≫ actualFibreNativeExtIso K L ρ hc i

/-- The independently constructed log coefficient atlas has the ORIGINAL unit/volume frame. -/
theorem familyNativeLogAtlasIso_eq_normalized (i : Fin 3) :
    familyNativeLogAtlasIso K i =
      nativeAtlasFromFrame K (logExt K) i (familyLogSchemeFrame K i) := by
  have he : familyLogSchemeFrame K i =
      familyHomSchemeFrame K i ≪≫ nativeKernelRestrictionFrame K i :=
    Iso.ext (familyLogSchemeFrame_hom K i)
  rw [he]
  calc
    _ = ((nativeRestrictionKappa K i).app (logExt K) ≪≫
          (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).mapIso
            (familyHomSchemeFrame K i) ≪≫
          ((nativeRestrictionKappa K i).app (extMatchingKernel K)).symm) ≪≫
        ((nativeRestrictionKappa K i).app (extMatchingKernel K) ≪≫
          (Scheme.Modules.restrictFunctor (nativeAtlasOpenIso K i).hom).mapIso
            (nativeKernelRestrictionFrame K i) ≪≫
          (Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom ≪≫
            (familyTildeOrientedExtFrame K i).symm)) := by
      rw [familyNativeLogAtlasIso, ← nativeAtlasFromFrame_original]
      rfl
    _ = _ := coefficient_atlas_comp (nativeRestrictionKappa K i)
      (familyHomSchemeFrame K i) (nativeKernelRestrictionFrame K i)
      (Scheme.Modules.restrictUnitIso (nativeAtlasOpenIso K i).hom ≪≫
        (familyTildeOrientedExtFrame K i).symm)

/-- The ACTUAL same-rho Hom/ideal comparison commutes with the ORIGINAL stock resolution chi. -/
theorem fieldLogComparison_nativeStockResolution_whole (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i)).map
      (fieldLogComparisonIso K L ρ hc).hom ≫ (fieldNativeLogAtlasIso K L ρ hc i).hom =
    ((nativeStockKappa K L ρ hc i).app (logExt K)).hom ≫
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
        (familyNativeLogAtlasIso K i).hom ≫ NativeExtWhole.actualFieldExtSheafHom K L ρ hc i := by
  have hβ : (actualFibreNativeExtIso K L ρ hc i).hom =
      ((nativeStockKappa K L ρ hc i).app (extMatchingKernel K)).hom ≫
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
        (nativeAtlasExtIso K i).hom ≫ NativeExtWhole.actualFieldExtSheafHom K L ρ hc i := by
    simpa only [← nativeStockKappa_W_eq_original K L ρ hc i] using
      NativeExtWhole.actualFibreNativeExtIso_hom_eq_resolution K L ρ hc i
  exact coefficient_resolution_paste
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i)))
    ((Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i)).map
      (fieldLogComparisonIso K L ρ hc).hom)
    (fieldNativeLogCoefficient K L ρ hc i).hom (actualFibreNativeExtIso K L ρ hc i).hom
    ((nativeStockKappa K L ρ hc i).app (logExt K))
    ((nativeStockKappa K L ρ hc i).app (extMatchingKernel K))
    (familyNativeLogCoefficient K i).hom (nativeAtlasExtIso K i).hom
    (NativeExtWhole.actualFieldExtSheafHom K L ρ hc i)
    (fieldLogComparison_nativeCoefficient_whole K L ρ hc i) hβ

/-- Independent original positive native atlas, from its actual homogeneous-coordinate frame. -/
def familyPositiveNativeAtlasIso (i : Fin 3) :
    (positiveLine K).restrict (nativeChart K i) ≅ familyTildeExt K i :=
  nativeAtlasFromFrame K (positiveLine K) i (familyPositiveSchemeFrame K i)

/-- The original P-to-true-log identification preserves the entire ORIGINAL native atlas. -/
theorem familyPositiveLog_nativeWhole (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (nativeChart K i)).map (positiveLogIso K).hom ≫
      (familyNativeLogAtlasIso K i).hom = (familyPositiveNativeAtlasIso K i).hom := by
  rw [familyNativeLogAtlasIso_eq_normalized]
  exact nativeAtlasFromFrame_naturality K (positiveLine K) (logExt K) i
    (positiveLogIso K).hom (familyPositiveSchemeFrame K i) (familyLogSchemeFrame K i)
    (familyPositiveLog_whole K i)

/-- The SAME original positive-to-log map has the full native beta/kappa/STOCK chi square. -/
theorem fieldPositiveLog_nativeStockResolution_whole (i : Fin 3) :
    (Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i)).map
      (fieldPositiveLogIso K L ρ hc).hom ≫ (fieldNativeLogAtlasIso K L ρ hc i).hom =
    ((nativeStockKappa K L ρ hc i).app (positiveLine K)).hom ≫
      (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i))).map
        (familyPositiveNativeAtlasIso K i).hom ≫ NativeExtWhole.actualFieldExtSheafHom K L ρ hc i :=
  compose_basechange_whole
    (Scheme.Modules.pullback (MarkedKernelBaseChange.actualFieldMap K L ρ hc))
    (Scheme.Modules.restrictFunctor (fieldNativeChart K L ρ i))
    (Scheme.Modules.restrictFunctor (nativeChart K i))
    (Scheme.Modules.pullback (Spec.map (fieldNativeBaseMap K L ρ hc i)))
    (nativeStockKappa K L ρ hc i) (positiveLogIso K).hom (fieldLogComparisonIso K L ρ hc).hom
    (familyPositiveNativeAtlasIso K i).hom (familyNativeLogAtlasIso K i).hom
    (fieldNativeLogAtlasIso K L ρ hc i).hom (NativeExtWhole.actualFieldExtSheafHom K L ρ hc i)
    (familyPositiveLog_nativeWhole K i) (fieldLogComparison_nativeStockResolution_whole K L ρ hc i)

end WP.Geometry.OriginalMarkedNativeNormalization
