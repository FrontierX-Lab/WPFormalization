import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.HomCongr
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u
namespace WP.Geometry.ModuleHomSheaf

variable (X : Scheme.{u}) (M N : X.Modules)

/-- Honest O-linear morphisms on the actual site restricted to U. -/
abbrev HomSection (U : X.Opens) := M.over U ⟶ N.over U

/-- Scalar action by the restriction of an actual section of O(U), at every subopen. -/
def sectionSMul (U : X.Opens) (r : Γ(X, U)) (φ : HomSection X M N U) :
    HomSection X M N U where
  val :=
    { app := fun V => ModuleCat.ofHom
        ((X.presheaf.map V.unop.hom.op r) • (φ.val.app V).hom)
      naturality := by
        intro V W f
        ext x
        change (X.presheaf.map W.unop.hom.op r) •
          ((φ.val.app W) ((M.over U).val.map f x)) =
          (N.over U).val.map f
            ((X.presheaf.map V.unop.hom.op r) • ((φ.val.app V) x))
        rw [PresheafOfModules.naturality_apply, PresheafOfModules.map_smul]
        congr 1
        exact X.presheaf.map_comp_apply _ _ r }

instance homSectionSMul (U : X.Opens) : SMul Γ(X, U) (HomSection X M N U) :=
  ⟨sectionSMul X M N U⟩

@[simp] theorem smul_app (U : X.Opens) (r : Γ(X, U)) (φ : HomSection X M N U)
    (V : (Over U)ᵒᵖ) (x : (M.over U).val.obj V) :
    (r • φ).val.app V x = X.presheaf.map V.unop.hom.op r • φ.val.app V x := rfl

instance homSectionModule (U : X.Opens) : Module Γ(X, U) (HomSection X M N U) where
  one_smul := by intro φ; ext V x; simp
  mul_smul := by intro r s φ; ext V x; simp [mul_smul]
  smul_zero := by
    intro r
    ext V x
    change X.presheaf.map V.unop.hom.op r • (0 : (N.over U).val.obj V) = 0
    exact smul_zero _
  smul_add := by intro r φ ψ; ext V x; simp [smul_add]
  add_smul := by intro r s φ; ext V x; simp [add_smul]
  zero_smul := by
    intro φ
    ext V x
    change X.presheaf.map V.unop.hom.op 0 • φ.val.app V x = 0
    rw [map_zero, zero_smul]

/-- Restriction is induced by the genuine restriction functor, not a transition formula. -/
def restrict {U V : X.Opens} (h : V ≤ U) (φ : HomSection X M N U) :
    HomSection X M N V :=
  (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).inv.app M ≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).map φ ≫
      (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).hom.app N

@[simp] theorem restrict_app {U V : X.Opens} (h : V ≤ U) (φ : HomSection X M N U)
    (A : (Over V)ᵒᵖ) (x : (M.over V).val.obj A) :
    (restrict X M N h φ).val.app A x =
      φ.val.app (op (Over.mk (A.unop.hom ≫ homOfLE h))) x := rfl

@[simp] theorem restrict_self (U : X.Opens) (φ : HomSection X M N U) :
    restrict X M N le_rfl φ = φ := by
  ext V x
  rfl

@[simp] theorem restrict_comp {U V W : X.Opens} (h : W ≤ V) (h' : V ≤ U)
    (φ : HomSection X M N U) :
    restrict X M N h (restrict X M N h' φ) = restrict X M N (h.trans h') φ := by
  ext A x
  rfl

@[simp] theorem restrict_smul {U V : X.Opens} (h : V ≤ U)
    (r : Γ(X, U)) (φ : HomSection X M N U) :
    restrict X M N h (r • φ) = X.presheaf.map (homOfLE h).op r • restrict X M N h φ := by
  ext A x
  simp only [restrict_app, smul_app]
  congr 1
  exact X.presheaf.map_comp_apply _ _ r


/-- The O-linear Hom presheaf uses actual local morphisms and actual restrictions. -/
def homPresheaf : X.PresheafOfModules where
  obj U := ModuleCat.of Γ(X, U.unop) (HomSection X M N U.unop)
  map {U V} f := by
    let T := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
      (ModuleCat.of Γ(X, V.unop) (HomSection X M N V.unop))
    exact ModuleCat.ofHom (Y := T)
      { toFun := restrict X M N f.unop.le
        map_add' := by
          intro φ ψ
          change restrict X M N f.unop.le (φ + ψ) =
            restrict X M N f.unop.le φ + restrict X M N f.unop.le ψ
          ext A x
          rfl
        map_smul' := restrict_smul X M N f.unop.le }
  map_id U := by ext φ; exact restrict_self X M N U.unop φ
  map_comp f g := by ext φ; exact (restrict_comp X M N g.unop.le f.unop.le φ).symm

/-- Forget only O-linearity, retaining the entire actual local additive morphism. -/
def forgetHomSection (U : X.Opens) (φ : HomSection X M N U) :
    (presheafHom M.presheaf N.presheaf).obj (op U) :=
  (PresheafOfModules.toPresheaf (X.ringCatSheaf.over U).obj).map φ.val

theorem forgetHomSection_injective (U : X.Opens) :
    Function.Injective (forgetHomSection X M N U) := by
  intro φ ψ h
  ext V x
  exact congrArg (fun a => a.app V x) h

@[simp] theorem forgetHomSection_restrict {U V : X.Opens} (h : V ≤ U)
    (φ : HomSection X M N U) :
    forgetHomSection X M N V (restrict X M N h φ) =
      (presheafHom M.presheaf N.presheaf).map (homOfLE h).op
        (forgetHomSection X M N U φ) := rfl

private theorem inf_cover {ι : Type u} (U : ι → X.Opens) (V : X.Opens) (hV : V ≤ iSup U) :
    V ≤ ⨆ i, V ⊓ U i := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hV hx)
  exact Opens.mem_iSup.mpr ⟨i, hx, hi⟩

/-- Local O-linearity is a genuine consequence of the target sheaf's uniqueness. -/
theorem locallyLinear_smul {ι : Type u} (U : ι → X.Opens)
    (a : ∀ i, HomSection X M N (U i))
    (b : (Over.forget (iSup U)).op ⋙ M.presheaf ⟶
      (Over.forget (iSup U)).op ⋙ N.presheaf)
    (hbapp : ∀ (i : ι) (V : X.Opens) (hV : V ≤ U i) (x : Γ(M, V)),
      b.app (op (Over.mk (homOfLE (hV.trans (le_iSup U i))))) x =
        (a i).val.app (op (Over.mk (homOfLE hV))) x)
    (V : (Over (iSup U))ᵒᵖ) (r : Γ(X, V.unop.left)) (x : Γ(M, V.unop.left)) :
    (show Γ(N, V.unop.left) from b.app V (r • x)) =
      r • (show Γ(N, V.unop.left) from b.app V x) := by
  let SN : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  apply SN.eq_of_locally_eq' (fun i => V.unop.left ⊓ U i) V.unop.left
    (fun _ => homOfLE inf_le_left) (inf_cover X U V.unop.left V.unop.hom.le)
  intro i
  let W := V.unop.left ⊓ U i
  let hw : W ⟶ V.unop.left := homOfLE inf_le_left
  let f : Over.mk (hw ≫ V.unop.hom) ⟶ V.unop := Over.homMk hw
  have hn (y : Γ(M, V.unop.left)) :
      b.app (op (Over.mk (hw ≫ V.unop.hom))) (M.presheaf.map hw.op y) =
        N.presheaf.map hw.op (b.app V y) := by
    exact ConcreteCategory.congr_hom (b.naturality f.op) y
  change N.presheaf.map hw.op (b.app V (r • x)) =
    N.presheaf.map hw.op (r • (show Γ(N, V.unop.left) from b.app V x))
  rw [← hn, M.map_smul, N.map_smul, ← hn]
  have he : hw ≫ V.unop.hom =
      homOfLE ((show W ≤ U i from inf_le_right).trans (le_iSup U i)) :=
    Subsingleton.elim _ _
  rw [he, hbapp i W inf_le_right, hbapp i W inf_le_right]
  let ai := (a i).val.app (op (Over.mk (homOfLE (show W ≤ U i from inf_le_right))))
  exact ai.hom.map_smul (X.presheaf.map hw.op r) (M.presheaf.map hw.op x)

/-- O-linearity descends under genuine sheaf gluing of the entire local additive maps. -/
theorem homPresheaf_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (homPresheaf X M N).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro ι U a hc
  let ordinary : TopCat.Sheaf (Type u) X :=
    ⟨presheafHom M.presheaf N.presheaf, N.isSheaf.hom M.presheaf⟩
  have hc' : TopCat.Presheaf.IsCompatible ordinary.obj U
      (fun i => forgetHomSection X M N (U i) (a i)) := by
    intro i j
    exact congrArg (forgetHomSection X M N (U i ⊓ U j)) (hc i j)
  obtain ⟨b0, hb, hu⟩ := ordinary.existsUnique_gluing U _ hc'
  let b : (Over.forget (iSup U)).op ⋙ M.presheaf ⟶
      (Over.forget (iSup U)).op ⋙ N.presheaf := b0
  have hbapp (i : ι) (V : X.Opens) (hV : V ≤ U i) (x : Γ(M, V)) :
      b.app (op (Over.mk (homOfLE (hV.trans (le_iSup U i))))) x =
        (a i).val.app (op (Over.mk (homOfLE hV))) x := by
    exact congrArg (fun f => f.app (op (Over.mk (homOfLE hV))) x) (hb i)
  have hlinear := locallyLinear_smul X M N U a b hbapp
  let φ : HomSection X M N (iSup U) :=
    { val :=
        { app := fun V => ModuleCat.ofHom
            { toFun := b.app V
              map_add' := map_add (b.app V).hom
              map_smul' := hlinear V }
          naturality := by
            intro V W f
            ext x
            exact ConcreteCategory.congr_hom (b.naturality f) x } }
  have hφ : forgetHomSection X M N (iSup U) φ = b := by
    apply NatTrans.ext
    funext V
    ext x
    rfl
  refine ⟨φ, ?_, ?_⟩
  · intro i
    apply forgetHomSection_injective X M N (U i)
    change forgetHomSection X M N (U i) (restrict X M N (le_iSup U i) φ) = _
    rw [forgetHomSection_restrict, hφ]
    exact hb i
  · intro ψ hψ
    apply forgetHomSection_injective X M N (iSup U)
    rw [hφ]
    apply hu
    intro i
    change (presheafHom M.presheaf N.presheaf).map (homOfLE (le_iSup U i)).op
      (forgetHomSection X M N (iSup U) ψ) = _
    rw [← forgetHomSection_restrict]
    exact congrArg (forgetHomSection X M N (U i)) (hψ i)

/-- The genuine sheaf of O-linear local morphisms. -/
def homSheaf : X.Modules where
  val := homPresheaf X M N
  isSheaf := homPresheaf_isSheaf X M N

/-- The real over-site Hom is equivalent to Hom on the actual open subscheme. -/
def homSectionSchemeEquiv (U : X.Opens) :
    HomSection X M N U ≃ (M.restrict U.ι ⟶ N.restrict U.ι) :=
  (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.homEquiv.trans
    (Iso.homCongr ((Scheme.Modules.overFunctorEquiv U).app M)
      ((Scheme.Modules.overFunctorEquiv U).app N))

/-- Sections over the over-site have their actual value on the terminal original open. -/
def overSectionsEquiv (U : X.Opens) : (N.over U).sections ≃ Γ(N, U) where
  toFun s := s.val (op (Over.mk (𝟙 U)))
  invFun n :=
    { val := fun (V : (Over U)ᵒᵖ) => N.presheaf.map V.unop.hom.op n
      property := by
        intro V W f
        change N.presheaf.map f.unop.left.op (N.presheaf.map V.unop.hom.op n) =
          N.presheaf.map W.unop.hom.op n
        exact (N.presheaf.map_comp_apply _ _ n).symm }
  left_inv s := by
    apply PresheafOfModules.sections_ext
    intro V
    exact s.property (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op
  right_inv n := by
    change N.presheaf.map (𝟙 (op U)) n = n
    simp

/-- Evaluation at 1 is a true equivalence, with inverse supplied by unitHomEquiv. -/
def unitSectionEquiv (U : X.Opens) :
    HomSection X (SheafOfModules.unit X.ringCatSheaf) N U ≃ Γ(N, U) :=
  (N.over U).unitHomEquiv.trans (overSectionsEquiv X N U)

@[simp] theorem unitSectionEquiv_apply (U : X.Opens)
    (φ : HomSection X (SheafOfModules.unit X.ringCatSheaf) N U) :
    unitSectionEquiv X N U φ = φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) := rfl

/-- The coefficient equivalence is O(U)-linear, rather than merely a bijection. -/
def unitSectionLinearEquiv (U : X.Opens) :
    HomSection X (SheafOfModules.unit X.ringCatSheaf) N U ≃ₗ[Γ(X, U)] Γ(N, U) where
  __ := unitSectionEquiv X N U
  map_add' := by intro φ ψ; rfl
  map_smul' := by
    intro r φ
    change X.presheaf.map (𝟙 U).op r • φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) =
      r • φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))
    rw [op_id, X.presheaf.map_id]
    rfl

theorem unitSectionEquiv_restrict {U V : X.Opens} (h : V ≤ U)
    (φ : HomSection X (SheafOfModules.unit X.ringCatSheaf) N U) :
    unitSectionEquiv X N V (restrict X _ N h φ) =
      N.presheaf.map (homOfLE h).op (unitSectionEquiv X N U φ) := by
  have hn := PresheafOfModules.naturality_apply φ.val
    (Over.homMk (homOfLE h) :
      Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U)).op (1 : Γ(X, U))
  change φ.val.app (op (Over.mk (homOfLE h)))
      (X.presheaf.map (homOfLE h).op 1) =
    N.presheaf.map (homOfLE h).op (φ.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U))) at hn
  rw [unitSectionEquiv_apply, unitSectionEquiv_apply, restrict_app]
  have he : (Over.mk (𝟙 V)).hom ≫ homOfLE h = homOfLE h := Category.id_comp _
  rw [he]
  simpa only [map_one] using hn

/-- Honest sheaf-level evaluation at 1, with its whole inverse. -/
def homUnitIso :
    homSheaf X (SheafOfModules.unit X.ringCatSheaf) N ≅ N :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => (unitSectionLinearEquiv X N U.unop).toModuleIso)
      (by
        intro U V f
        ext φ
        exact unitSectionEquiv_restrict X N f.unop.le φ))

/-- Evaluation is O(U)-bilinear and is defined from the actual local module map. -/
def evaluation (U : X.Opens) :
    HomSection X M N U →ₗ[Γ(X, U)] (Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U)) where
  toFun φ := (φ.val.app (op (Over.mk (𝟙 U)))).hom
  map_add' := by intro φ ψ; rfl
  map_smul' := by
    intro r φ
    ext x
    change X.presheaf.map (𝟙 U).op r • φ.val.app (op (Over.mk (𝟙 U))) x =
      r • φ.val.app (op (Over.mk (𝟙 U))) x
    rw [op_id, X.presheaf.map_id]
    rfl

section Functorial
variable {M' N' : X.Modules} (f : M' ⟶ M) (g : N ⟶ N')

/-- Genuine pre/postcomposition acts on the entire local O-linear Hom. -/
def mapHom : homSheaf X M N ⟶ homSheaf X M' N' where
  val.app U := ModuleCat.ofHom
    { toFun := fun φ => f.over U.unop ≫ φ ≫ g.over U.unop
      map_add' := by intro φ ψ; ext V x; simp
      map_smul' := by
        intro r φ
        ext V x
        simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
          ModuleCat.comp_apply, smul_app]
        exact (g.val.app (op V.unop.left)).hom.map_smul _ _ }
  val.naturality := by
    intro U V h
    ext φ
    rfl

end Functorial

end WP.Geometry.ModuleHomSheaf
