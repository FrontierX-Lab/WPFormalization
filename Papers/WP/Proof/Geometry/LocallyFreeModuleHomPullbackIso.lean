import Papers.WP.Proof.Geometry.ModuleHomUnitPullback
import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackIsomorphism

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.ModuleHomSheaf.UnitPullback
universe u
namespace WP.Geometry.ModuleHomSheaf.LineFrame
/-- Entire pushforward-composite extensionality for arbitrary genuine module maps. -/
theorem schemePushforward_comp_ext {S T : Scheme.{u}} (g : S ⟶ T)
    {A D : T.Modules} {B C : S.Modules}
    (a : A ⟶ (Scheme.Modules.pushforward g).obj B) (b : B ⟶ C)
    (c : A ⟶ D) (d : D ⟶ (Scheme.Modules.pushforward g).obj C)
    (h : ∀ (V : T.Opens) (x : Γ(A, V)),
      b.app (g ⁻¹ᵁ V) (a.app V x) = d.app V (c.app V x)) :
    a ≫ (Scheme.Modules.pushforward g).map b = c ≫ d := by
  apply schemeHom_ext_apply
  intro V x
  exact (schemeHom_comp_apply a _ V x).trans
    ((schemeHom_pushforward_apply g b V _).trans
      ((h V x).trans (schemeHom_comp_apply c d V x).symm))

/-- The actual component of a genuine over-site module map on the original physical open. -/
def overMapValue (Z : Scheme.{u}) (A B : Z.Modules) (V : Z.Opens)
    (s : A.over V ⟶ B.over V) {W : Z.Opens} (h : W ≤ V) (x : Γ(A, W)) : Γ(B, W) :=
  s.val.app (op (Over.mk (homOfLE h))) x

/-- Naturality is the ORIGINAL over-map naturality, with no Hom or frame definition expanded. -/
theorem overMapValue_naturality (Z : Scheme.{u}) (A B : Z.Modules) (V : Z.Opens)
    (s : A.over V ⟶ B.over V) {W T : Z.Opens} (hW : W ≤ V) (h : T ≤ W)
    (x : Γ(A, W)) :
    overMapValue Z A B V s (h.trans hW) (A.presheaf.map (homOfLE h).op x) =
      B.presheaf.map (homOfLE h).op (overMapValue Z A B V s hW x) := by
  let k : Over.mk (homOfLE (h.trans hW)) ⟶ Over.mk (homOfLE hW) :=
    Over.homMk (homOfLE h)
  exact PresheafOfModules.naturality_apply s.val k.op x

/-- Arbitrary genuine over-site module isos transport to the SAME open subscheme. -/
def schemeOverIso (Z : Scheme.{u}) (A B : Z.Modules) (V : Z.Opens)
    (s : A.over V ≅ B.over V) : A.restrict V.ι ≅ B.restrict V.ι :=
  ((Scheme.Modules.overFunctorEquiv V).app A).symm ≪≫
    (Scheme.Modules.overEquiv V).functor.mapIso s ≪≫
      (Scheme.Modules.overFunctorEquiv V).app B

/-- The scheme transport component is the actual original over-map component. -/
theorem schemeOverIso_app (Z : Scheme.{u}) (A B : Z.Modules) (V : Z.Opens)
    (s : A.over V ≅ B.over V) (W : V.toScheme.Opens) (x : Γ(A.restrict V.ι, W)) :
    Scheme.Modules.Hom.app (schemeOverIso Z A B V s).hom W x =
      overMapValue Z A B V s.hom (V.ι_image_le W) x := rfl

variable (Y : Scheme.{u}) (M N : Y.Modules)

theorem restrict_compose {P : Y.Modules} {U V : Y.Opens} (h : V ≤ U)
    (a : HomSection Y M N U) (b : HomSection Y N P U) :
    restrict Y M P h (a ≫ b) = restrict Y M N h a ≫ restrict Y N P h b := by
  ext A x
  rfl

theorem restrict_identity {U V : Y.Opens} (h : V ≤ U) :
    restrict Y M M h (𝟙 _) = 𝟙 _ := by
  ext A x
  rfl

variable {U : Y.Opens}
    (e : M.over U ≅ (SheafOfModules.unit Y.ringCatSheaf).over U)

/-- Restrict the GIVEN honest module frame by the original over-site restriction functor. -/
def restrictedFrame {V : Y.Opens} (h : V ≤ U) :
    M.over V ≅ (SheafOfModules.unit Y.ringCatSheaf).over V where
  hom := restrict Y M _ h e.hom
  inv := restrict Y _ M h e.inv
  hom_inv_id := by rw [← restrict_compose, Iso.hom_inv_id, restrict_identity]
  inv_hom_id := by rw [← restrict_compose, Iso.inv_hom_id, restrict_identity]

/-- The whole O(V)-linear coefficient equivalence comes from actual precomposition and unit eval. -/
def frameCoefficientEquiv {V : Y.Opens} (h : V ≤ U) :
    HomSection Y M N V ≃ₗ[Γ(Y, V)] Γ(N, V) where
  toFun φ := unitSectionLinearEquiv Y N V ((restrictedFrame Y M e h).inv ≫ φ)
  invFun n := (restrictedFrame Y M e h).hom ≫ (unitSectionLinearEquiv Y N V).symm n
  left_inv φ := by
    simp only [LinearEquiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  right_inv n := by
    simp only [Iso.inv_hom_id_assoc, LinearEquiv.apply_symm_apply]
  map_add' := by
    intro φ ψ
    simp only [Preadditive.comp_add, map_add]
  map_smul' := by
    intro r φ
    change unitSectionLinearEquiv Y N V ((restrictedFrame Y M e h).inv ≫ (r • φ)) = _
    rw [← (unitSectionLinearEquiv Y N V).map_smul]
    congr 1

@[simp] theorem frameCoefficientEquiv_apply {V : Y.Opens} (h : V ≤ U)
    (φ : HomSection Y M N V) :
    frameCoefficientEquiv Y M N e h φ =
      unitSectionEquiv Y N V (restrict Y _ M h e.inv ≫ φ) := rfl

/-- Compatibility of the whole coefficient equivalences follows from TRUE restriction of maps. -/
theorem frameCoefficient_restrict {V W : Y.Opens} (hV : V ≤ U) (h : W ≤ V)
    (φ : HomSection Y M N V) :
    frameCoefficientEquiv Y M N e (h.trans hV) (restrict Y M N h φ) =
      N.presheaf.map (homOfLE h).op (frameCoefficientEquiv Y M N e hV φ) := by
  rw [frameCoefficientEquiv_apply, frameCoefficientEquiv_apply,
    ← WP.Geometry.ModuleHomSheaf.restrict_comp Y _ M h hV e.inv,
    ← restrict_compose, unitSectionEquiv_restrict]

/-- Coefficients commute with the ORIGINAL Hom-presheaf map for every physical-open arrow. -/
theorem frameCoefficient_presheaf_map {V W : Y.Opens} (hV : V ≤ U) (k : W ⟶ V)
    (φ : HomSection Y M N V) :
    frameCoefficientEquiv Y M N e (k.le.trans hV)
      ((homSheaf Y M N).presheaf.map k.op φ) =
    N.presheaf.map k.op (frameCoefficientEquiv Y M N e hV φ) :=
  frameCoefficient_restrict Y M N e hV k.le φ

/-- A real local unit frame identifies the original Hom sheaf over U with N over U. -/
def overHomFrameIso : (homSheaf Y M N).over U ≅ N.over U :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun A => (frameCoefficientEquiv Y M N e A.unop.hom.le).toModuleIso)
      (by
        intro A B g
        ext φ
        exact frameCoefficient_restrict Y M N e A.unop.hom.le g.unop.left.le φ))

@[simp] theorem overHomFrameIso_app (A : (Over U)ᵒᵖ)
    (φ : HomSection Y M N A.unop.left) :
    ((overHomFrameIso Y M N e).hom).val.app A φ =
      frameCoefficientEquiv Y M N e A.unop.hom.le φ := rfl

/-- Restriction of an actual global map is the same original global map over the smaller open. -/
theorem restrict_over {A B : Y.Modules} (a : A ⟶ B) {V W : Y.Opens} (h : W ≤ V) :
    restrict Y A B h (a.over V) = a.over W := by
  ext T x
  rfl

variable {X : Scheme.{u}} (f : X ⟶ Y)

/-- The target unit frame is PRODUCED by the original local pullback and actual unit pullback. -/
def pulledFrame : ((Scheme.Modules.pullback f).obj M).over (f ⁻¹ᵁ U) ≅
    (SheafOfModules.unit X.ringCatSheaf).over (f ⁻¹ᵁ U) :=
  localPullOverIso f U e ≪≫
    (SheafOfModules.overFunctor X.ringCatSheaf (f ⁻¹ᵁ U)).mapIso (unitPullbackIso f)

/-- The produced frame on every smaller physical preimage has the original pulled inverse. -/
theorem pulledFrame_restrict_inv {V : Y.Opens} (h : V ≤ U) :
    (restrictedFrame X ((Scheme.Modules.pullback f).obj M) (pulledFrame Y M e f)
      ((Opens.map f.base).map (homOfLE h)).le).inv =
    (unitPullbackIso f).inv.over (f ⁻¹ᵁ V) ≫
      localPullSection f (SheafOfModules.unit Y.ringCatSheaf) M V
        (restrict Y _ M h e.inv) := by
  change restrict X _ _ ((Opens.map f.base).map (homOfLE h)).le
    ((unitPullbackIso f).inv.over (f ⁻¹ᵁ U) ≫ localPullSection f _ M U e.inv) = _
  rw [restrict_compose, restrict_over, localPullSection_restrict]

/-- Actual frame coefficients of Hom pullback are the original unit coefficients. -/
theorem framePullback_coefficient {V : Y.Opens} (h : V ≤ U)
    (φ : HomSection Y M N V) :
    frameCoefficientEquiv X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)
      ((Opens.map f.base).map (homOfLE h)).le (localPullSection f M N V φ) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
      (frameCoefficientEquiv Y M N e h φ) := by
  have he := pulledFrame_restrict_inv Y M e f h
  change restrict X _ _ ((Opens.map f.base).map (homOfLE h)).le
    (pulledFrame Y M e f).inv = _ at he
  rw [frameCoefficientEquiv_apply, frameCoefficientEquiv_apply, he, Category.assoc,
    ← localPullSection_comp, localPullSection_unit_value]

/-- The genuine over-frame coefficient iso, transported to the SAME actual open subscheme. -/
def schemeHomFrameIso : (homSheaf Y M N).restrict U.ι ≅ N.restrict U.ι :=
  schemeOverIso Y (homSheaf Y M N) N U (overHomFrameIso Y M N e)

/-- Every component is the original physical-open coefficient, including all smaller opens. -/
theorem schemeHomFrameIso_app (V : U.toScheme.Opens)
    (φ : HomSection Y M N (U.ι ''ᵁ V)) :
    Scheme.Modules.Hom.app (schemeHomFrameIso Y M N e).hom V φ =
      frameCoefficientEquiv Y M N e (U.ι_image_le V) φ := rfl

/-- A genuine local target map normalizes an original coefficient; all modules are arbitrary. -/
theorem overTargetRestrictedCoefficient_pre (A : Y.Modules) (P Q : X.Modules)
    (d : P.over (f ⁻¹ᵁ U) ≅ Q.over (f ⁻¹ᵁ U))
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (V : U.toScheme.Opens) (x : Γ(A.restrict U.ι, V)) :
    Scheme.Modules.Hom.app (schemeOverIso X P Q (f ⁻¹ᵁ U) d).hom
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V)
      ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ).app V x) =
    overMapValue X P Q (f ⁻¹ᵁ U) d.hom ((f ⁻¹ᵁ U).ι_image_le _)
      (P.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
        (θ.app (U.ι ''ᵁ V) x)) := by
  calc
    _ = overMapValue X P Q (f ⁻¹ᵁ U) d.hom ((f ⁻¹ᵁ U).ι_image_le _)
        ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ).app V x) :=
      schemeOverIso_app X P Q (f ⁻¹ᵁ U) d _ _
    _ = _ := congrArg (overMapValue X P Q (f ⁻¹ᵁ U) d.hom ((f ⁻¹ᵁ U).ι_image_le _))
      (restrictedCoefficient_app f A P θ U V x)

/-- Original over-map naturality for the precise physical-open arrow, including eqToHom arrows. -/
theorem overMapValue_naturality_arrow (Z : Scheme.{u}) (A B : Z.Modules) (V : Z.Opens)
    (s : A.over V ⟶ B.over V) {W T : Z.Opens} (hW : W ≤ V) (k : T ⟶ W)
    (x : Γ(A, W)) :
    overMapValue Z A B V s (k.le.trans hW) (A.presheaf.map k.op x) =
      B.presheaf.map k.op (overMapValue Z A B V s hW x) := by
  let q : Over.mk (homOfLE (k.le.trans hW)) ⟶ Over.mk (homOfLE hW) := Over.homMk k
  exact PresheafOfModules.naturality_apply s.val q.op x

/-- Target-side original coefficient normalization followed by the genuine over-map naturality. -/
theorem overTargetRestrictedCoefficient (A : Y.Modules) (P Q : X.Modules)
    (d : P.over (f ⁻¹ᵁ U) ≅ Q.over (f ⁻¹ᵁ U))
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (V : U.toScheme.Opens) (x : Γ(A.restrict U.ι, V)) :
    Scheme.Modules.Hom.app (schemeOverIso X P Q (f ⁻¹ᵁ U) d).hom
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V)
      ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ).app V x) =
    Q.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
      (overMapValue X P Q (f ⁻¹ᵁ U) d.hom
        ((Opens.map f.base).map (homOfLE (U.ι_image_le V))).le
        (θ.app (U.ι ''ᵁ V) x)) :=
  (overTargetRestrictedCoefficient_pre (Y := Y) (f := f) A P Q d θ V x).trans
    (overMapValue_naturality_arrow X P Q (f ⁻¹ᵁ U) d.hom
      ((Opens.map f.base).map (homOfLE (U.ι_image_le V))).le
      (eqToHom (chartPreimageImage_eq f U V)) (θ.app (U.ι ''ᵁ V) x))

/-- Source-side original coefficient normalization for an arbitrary genuine local module iso. -/
theorem overSourceRestrictedCoefficient (A B : Y.Modules)
    (a : A.over U ≅ B.over U) (Q : X.Modules)
    (η : B ⟶ (Scheme.Modules.pushforward f).obj Q)
    (V : U.toScheme.Opens) (x : Γ(A.restrict U.ι, V)) :
    (WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B Q η).app V
      (Scheme.Modules.Hom.app (schemeOverIso Y A B U a).hom V x) =
    Q.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op
      (η.app (U.ι ''ᵁ V) (overMapValue Y A B U a.hom (U.ι_image_le V) x)) :=
  (congrArg ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B Q η).app V)
    (schemeOverIso_app Y A B U a V x)).trans
      (restrictedCoefficient_app f B Q η U V (overMapValue Y A B U a.hom _ x))

/-- A proved original coefficient identity gives its true chart identity in arbitrary over-isos. -/
theorem overRestrictedCoefficient_app (A B : Y.Modules) (P Q : X.Modules)
    (a : A.over U ≅ B.over U) (d : P.over (f ⁻¹ᵁ U) ≅ Q.over (f ⁻¹ᵁ U))
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (η : B ⟶ (Scheme.Modules.pushforward f).obj Q)
    (hc : ∀ (V : Y.Opens) (h : V ≤ U) (x : Γ(A, V)),
      overMapValue X P Q (f ⁻¹ᵁ U) d.hom ((Opens.map f.base).map (homOfLE h)).le
        (θ.app V x) = η.app V (overMapValue Y A B U a.hom h x))
    (V : U.toScheme.Opens) (x : Γ(A.restrict U.ι, V)) :
    Scheme.Modules.Hom.app (schemeOverIso X P Q (f ⁻¹ᵁ U) d).hom
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U ⁻¹ᵁ V)
      ((WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ).app V x) =
    (WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B Q η).app V
      (Scheme.Modules.Hom.app (schemeOverIso Y A B U a).hom V x) :=
  (overTargetRestrictedCoefficient (Y := Y) (f := f) A P Q d θ V x).trans
    ((congrArg (fun z => Q.presheaf.map (eqToHom (chartPreimageImage_eq f U V)).op z)
      (hc (U.ι ''ᵁ V) (U.ι_image_le V) x)).trans
        (overSourceRestrictedCoefficient (Y := Y) (f := f) A B a Q η V x).symm)

/-- ENTIRE restriction square for arbitrary genuine over-isos and proved original coefficients. -/
theorem overRestrictedCoefficient (A B : Y.Modules) (P Q : X.Modules)
    (a : A.over U ≅ B.over U) (d : P.over (f ⁻¹ᵁ U) ≅ Q.over (f ⁻¹ᵁ U))
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (η : B ⟶ (Scheme.Modules.pushforward f).obj Q)
    (hc : ∀ (V : Y.Opens) (h : V ≤ U) (x : Γ(A, V)),
      overMapValue X P Q (f ⁻¹ᵁ U) d.hom ((Opens.map f.base).map (homOfLE h)).le
        (θ.app V x) = η.app V (overMapValue Y A B U a.hom h x)) :
    WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ ≫
      (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (schemeOverIso X P Q (f ⁻¹ᵁ U) d).hom =
    (schemeOverIso Y A B U a).hom ≫
      WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B Q η :=
  schemePushforward_comp_ext (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)
    _ _ _ _ (fun V x => overRestrictedCoefficient_app (Y := Y) (f := f) A B P Q a d θ η hc V x)

/-- The over-frame iso uses exactly the previously proved O-linear coefficient equivalence. -/
theorem overHomFrameIso_value {V : Y.Opens} (h : V ≤ U) (φ : HomSection Y M N V) :
    overMapValue Y (homSheaf Y M N) N U (overHomFrameIso Y M N e).hom h φ =
      frameCoefficientEquiv Y M N e h φ := rfl

/-- The ORIGINAL scheme-level coefficient map has the original actual local pullback value. -/
theorem coefficientMap_scheme_app (V : Y.Opens) (φ : HomSection Y M N V) :
    (coefficientMap f M N).app V φ = localPullSection f M N V φ := rfl

/-- Actual coefficient maps satisfy the already proved frame formula, before scheme restriction. -/
theorem frameCoefficient_originalMap {V : Y.Opens} (h : V ≤ U)
    (φ : HomSection Y M N V) :
    frameCoefficientEquiv X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)
      ((Opens.map f.base).map (homOfLE h)).le ((coefficientMap f M N).app V φ) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
      (frameCoefficientEquiv Y M N e h φ) :=
  (congrArg (frameCoefficientEquiv X ((Scheme.Modules.pullback f).obj M)
    ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)
    ((Opens.map f.base).map (homOfLE h)).le) (coefficientMap_scheme_app Y M N f V φ)).trans
      (framePullback_coefficient Y M N e f h φ)

/-- Both actual over-isos satisfy the coefficient identity required by general transport. -/
theorem overFrameCoefficient_originalMap {V : Y.Opens} (h : V ≤ U)
    (φ : Γ(homSheaf Y M N, V)) :
    overMapValue X
      (homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))
      ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)
      (overHomFrameIso X ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)).hom
      ((Opens.map f.base).map (homOfLE h)).le ((coefficientMap f M N).app V φ) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
      (overMapValue Y (homSheaf Y M N) N U (overHomFrameIso Y M N e).hom h φ) :=
  (overHomFrameIso_value X ((Scheme.Modules.pullback f).obj M)
    ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)
    ((Opens.map f.base).map (homOfLE h)).le ((coefficientMap f M N).app V φ)).trans
      ((frameCoefficient_originalMap Y M N e f h φ).trans
        (congrArg (fun z =>
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V z)
          (overHomFrameIso_value Y M N e h φ).symm))

/-- The original Hom coefficient has the ENTIRE chart square, with both over-frames produced. -/
theorem frameRestrictedCoefficient :
    WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U (homSheaf Y M N)
      (homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))
      (coefficientMap f M N) ≫
      (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
        (schemeHomFrameIso X ((Scheme.Modules.pullback f).obj M)
          ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)).hom =
    (schemeHomFrameIso Y M N e).hom ≫
      WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U N
        ((Scheme.Modules.pullback f).obj N)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N) :=
  overRestrictedCoefficient (Y := Y) (f := f)
    (homSheaf Y M N) N
    (homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))
    ((Scheme.Modules.pullback f).obj N) (overHomFrameIso Y M N e)
    (overHomFrameIso X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f))
    (coefficientMap f M N) ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N)
    (fun _V h φ => overFrameCoefficient_originalMap Y M N e f h φ)

/-- Postcomposition of the ORIGINAL restricted adjoint is its original coefficient square. -/
theorem restrictedAdjoint_after_target (A : Y.Modules) (P Q : X.Modules)
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (β : P.restrict (f ⁻¹ᵁ U).ι ⟶ Q.restrict (f ⁻¹ᵁ U).ι) :
    (Scheme.Modules.pullbackPushforwardAdjunction
      (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _
      ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app A ≫
        (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
          (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm θ) ≫ β) =
    WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ ≫
      (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map β := by
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso_adjunction]

/-- A PROVED original coefficient square gives the whole original adjoint square. -/
theorem framedAdjoint_square (A B : Y.Modules) (P : X.Modules)
    (θ : A ⟶ (Scheme.Modules.pushforward f).obj P)
    (a : A.restrict U.ι ≅ B.restrict U.ι)
    (b : P.restrict (f ⁻¹ᵁ U).ι ≅ ((Scheme.Modules.pullback f).obj B).restrict (f ⁻¹ᵁ U).ι)
    (hc : WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ ≫
      (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map b.hom =
      a.hom ≫ WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B
        ((Scheme.Modules.pullback f).obj B)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B)) :
    (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app A ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map
        (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm θ) ≫ b.hom =
    (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map a.hom ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app B := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction
    (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _).injective
  calc
    _ = WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U A P θ ≫
        (Scheme.Modules.pushforward (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
          b.hom := restrictedAdjoint_after_target (Y := Y) (f := f) A P _ θ b.hom
    _ = a.hom ≫ WP.Geometry.ThreeChartLineSheaf.restrictedCoefficient f U B
        ((Scheme.Modules.pullback f).obj B)
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app B) := hc
    _ = a.hom ≫ (Scheme.Modules.pullbackPushforwardAdjunction
        (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).homEquiv _ _
          ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app B) :=
      congrArg (fun z => a.hom ≫ z) (restriction_unit_adjunction f B U).symm
    _ = _ := (Adjunction.homEquiv_naturality_left _ _ _).symm

/-- Entire normalized chart square for the ACTUAL canonical Hom comparison in a true line frame. -/
theorem comparison_frame_square :
    (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app (homSheaf Y M N) ≫
      (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (comparison f M N) ≫
      (schemeHomFrameIso X ((Scheme.Modules.pullback f).obj M)
        ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f)).hom =
    (Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).map
      (schemeHomFrameIso Y M N e).hom ≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).inv.app N :=
  framedAdjoint_square (Y := Y) (f := f) (homSheaf Y M N) N
    (homSheaf X ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N))
    (coefficientMap f M N) (schemeHomFrameIso Y M N e)
    (schemeHomFrameIso X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f))
    (frameRestrictedCoefficient Y M N e f)

/-- Isomorphy follows from an actual commuting square with three genuine isos. -/
theorem isIso_of_iso_square {C : Type*} [Category* C] {A B D E : C}
    (a : A ≅ B) (b : D ≅ E) (s : A ≅ E) (t : B ⟶ D)
    (h : a.hom ≫ t ≫ b.hom = s.hom) : IsIso t := by
  have : IsIso (a.hom ≫ t ≫ b.hom) := by rw [h]; infer_instance
  have : IsIso (t ≫ b.hom) := IsIso.of_isIso_comp_left a.hom _
  exact IsIso.of_isIso_comp_right t b.hom

include e in
/-- Canonical Hom comparison is invertible on every true rank-one source chart. -/
theorem comparison_restrict_isIso :
    IsIso ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (comparison f M N)) :=
  isIso_of_iso_square
    ((WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).symm.app (homSheaf Y M N))
    (schemeHomFrameIso X ((Scheme.Modules.pullback f).obj M)
      ((Scheme.Modules.pullback f).obj N) (pulledFrame Y M e f))
    ((Scheme.Modules.pullback (WP.Geometry.ThreeChartLineSheaf.openChartMap f U)).mapIso
      (schemeHomFrameIso Y M N e) ≪≫
      (WP.Geometry.ThreeChartLineSheaf.restrictPullbackIso f U).symm.app N)
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).map (comparison f M N))
    (comparison_frame_square Y M N e f)

/-- Genuine local rank-one source frames make the ORIGINAL canonical comparison a global iso.
No flatness, surjectivity, target freeness, or desired comparison square is supplied. -/
theorem comparison_isIso_of_unit_frames {ι : Type*} (V : ι → Y.Opens) (hV : iSup V = ⊤)
    (frames : ∀ i, M.over (V i) ≅ (SheafOfModules.unit Y.ringCatSheaf).over (V i)) :
    IsIso (comparison f M N) :=
  WP.Geometry.ThreeChartLineSheaf.isIso_of_scheme_restrictions (comparison f M N)
    (fun i => f ⁻¹ᵁ V i) (f.iSup_preimage_eq_top hV)
    (fun i => comparison_restrict_isIso Y M N (frames i) f)

end WP.Geometry.ModuleHomSheaf.LineFrame
