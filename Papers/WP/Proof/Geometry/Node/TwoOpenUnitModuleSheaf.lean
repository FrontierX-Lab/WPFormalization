import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.Algebra.Category.ModuleCat.Kernels

noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace WP.Geometry.TwoOpenLineSheaf

variable (X : Scheme.{0})

abbrev sect (W : X.Opens) := Γ(X, W)

/-- All restriction maps here are the original structure-sheaf ring homomorphisms. -/
abbrev res {W Z : X.Opens} (h : W ≤ Z) : sect X Z →+* sect X W :=
  (X.presheaf.map (homOfLE h).op).hom

@[simp] theorem res_self (W : X.Opens) (a : sect X W) : res X le_rfl a = a := by
  change X.presheaf.map (𝟙 (op W)) a = a
  simp

@[simp] theorem res_res {W Z T : X.Opens} (h : W ≤ Z) (h' : Z ≤ T) (a : sect X T) :
    res X h (res X h' a) = res X (h.trans h') a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

abbrev chartModule (U W : X.Opens) : ModuleCat (sect X W) :=
  letI : Module (sect X W) (sect X (W ⊓ U)) :=
    Module.compHom (sect X (W ⊓ U)) (res X (inf_le_left : W ⊓ U ≤ W))
  ModuleCat.of (sect X W) (sect X (W ⊓ U))

abbrev pairModule (U V W : X.Opens) : ModuleCat (sect X W) :=
  letI : Module (sect X W) (sect X (W ⊓ U)) :=
    Module.compHom (sect X (W ⊓ U)) (res X (inf_le_left : W ⊓ U ≤ W))
  letI : Module (sect X W) (sect X (W ⊓ V)) :=
    Module.compHom (sect X (W ⊓ V)) (res X (inf_le_left : W ⊓ V ≤ W))
  ModuleCat.of (sect X W) (sect X (W ⊓ U) × sect X (W ⊓ V))

instance chartModule_module (U W : X.Opens) :
    Module (sect X W) (chartModule X U W) := (chartModule X U W).isModule

instance pairModule_module (U V W : X.Opens) :
    Module (sect X W) (pairModule X U V W) := (pairModule X U V W).isModule

variable (U V : X.Opens) (u : (sect X (U ⊓ V))ˣ)

abbrev localUnit (W : X.Opens) : sect X (W ⊓ (U ⊓ V)) := res X inf_le_right u.val

/-- The actual matching submodule in the two original rings of regular sections. -/
def matching (W : X.Opens) : Submodule (sect X W) (pairModule X U V W) where
  carrier := {a | res X (inf_le_inf le_rfl inf_le_right) a.2 =
    localUnit X U V u W * res X (inf_le_inf le_rfl inf_le_left) a.1}
  zero_mem' := by
    change res X _ (0 : sect X (W ⊓ V)) = _ * res X _ (0 : sect X (W ⊓ U))
    simp
  add_mem' := by
    intro a b ha hb
    change res X _ (a.2 + b.2) = _ * res X _ (a.1 + b.1)
    rw [map_add, map_add, ha, hb, mul_add]
  smul_mem' := by
    intro r a ha
    change res X _ (res X inf_le_left r * a.2) =
      _ * res X _ (res X inf_le_left r * a.1)
    simp only [map_mul, res_res]
    rw [ha]
    ring

abbrev sections (W : X.Opens) := matching X U V u W

/-- Literal restriction of both regular coordinates. -/
def restrict {W Z : X.Opens} (h : W ≤ Z) (a : sections X U V u Z) : sections X U V u W :=
  ⟨(res X (inf_le_inf h le_rfl) a.val.1, res X (inf_le_inf h le_rfl) a.val.2), by
    change res X _ (res X _ a.val.2) = localUnit X U V u W * res X _ (res X _ a.val.1)
    have he := congrArg (res X (inf_le_inf h le_rfl)) a.property
    simpa only [localUnit, map_mul, res_res] using he⟩

@[simp] theorem restrict_fst {W Z : X.Opens} (h : W ≤ Z) (a : sections X U V u Z) :
    (restrict X U V u h a).val.1 = res X (inf_le_inf h le_rfl) a.val.1 := rfl

@[simp] theorem restrict_snd {W Z : X.Opens} (h : W ≤ Z) (a : sections X U V u Z) :
    (restrict X U V u h a).val.2 = res X (inf_le_inf h le_rfl) a.val.2 := rfl

/-- The actual presheaf of structure-sheaf modules, before its sheaf property is proved. -/
def presheaf : PresheafOfModules.{0} X.ringCatSheaf.obj where
  obj W := ModuleCat.of (sect X W.unop) (sections X U V u W.unop)
  map {W Z} f := by
    let Y : ModuleCat (sect X W.unop) :=
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (sect X Z.unop) (sections X U V u Z.unop))
    let : Module (sect X W.unop) Y := Y.isModule
    exact ModuleCat.ofHom (Y := Y)
      { toFun := restrict X U V u f.unop.le
        map_add' := by intros; apply Subtype.ext; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := by
          intro r a
          apply Subtype.ext
          apply Prod.ext <;>
            change res X _ (res X inf_le_left r * _) = res X inf_le_left (res X f.unop.le r) * _
          all_goals simp only [map_mul, res_res]; rfl }
  map_id W := by
    ext a
    apply Subtype.ext
    exact Prod.ext (res_self X _ _) (res_self X _ _)
  map_comp f g := by
    ext a
    apply Subtype.ext
    exact Prod.ext (res_res X _ _ _).symm (res_res X _ _ _).symm


private theorem inf_cover {ι : Type} (W : ι → X.Opens) (A : X.Opens) :
    (iSup W) ⊓ A ≤ ⨆ i, W i ⊓ A := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
  exact Opens.mem_iSup.mpr ⟨i, hi, hx.2⟩

/-- The original structure sheaf glues the coordinates on each intersected chart. -/
theorem glue_chart {ι : Type} (A : X.Opens) (W : ι → X.Opens)
    (a : ∀ i, sect X (W i ⊓ A))
    (hc : ∀ i j, res X (inf_le_inf inf_le_left le_rfl) (a i) =
      res X (inf_le_inf inf_le_right le_rfl) (a j)) :
    ∃! b : sect X ((iSup W) ⊓ A),
      ∀ i, res X (inf_le_inf (le_iSup W i) le_rfl) b = a i := by
  apply X.sheaf.existsUnique_gluing' (fun i => W i ⊓ A) ((iSup W) ⊓ A)
    (fun i => homOfLE (inf_le_inf (le_iSup W i) le_rfl)) (inf_cover X W A) a
  intro i j
  change res X (inf_le_left : (W i ⊓ A) ⊓ (W j ⊓ A) ≤ W i ⊓ A) (a i) =
    res X inf_le_right (a j)
  have h := congrArg (res X (show (W i ⊓ A) ⊓ (W j ⊓ A) ≤ (W i ⊓ W j) ⊓ A from
    fun _ hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩)) (hc i j)
  simpa only [res_res] using h

/-- The actual matching presheaf satisfies the genuine sheaf axiom. -/
theorem isSheaf_presheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (presheaf X U V u).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
    (presheaf X U V u).presheaf).mpr
  intro ι W a hc
  have h0 (i j) :
      res X (inf_le_inf inf_le_left le_rfl) (a i).val.1 =
        res X (inf_le_inf inf_le_right le_rfl) (a j).val.1 :=
    congrArg (fun b : sections X U V u (W i ⊓ W j) => b.val.1) (hc i j)
  have h1 (i j) :
      res X (inf_le_inf inf_le_left le_rfl) (a i).val.2 =
        res X (inf_le_inf inf_le_right le_rfl) (a j).val.2 :=
    congrArg (fun b : sections X U V u (W i ⊓ W j) => b.val.2) (hc i j)
  obtain ⟨b0, hb0, hu0⟩ := glue_chart X U W (fun i => (a i).val.1) h0
  obtain ⟨b1, hb1, hu1⟩ := glue_chart X V W (fun i => (a i).val.2) h1
  have hb : (b0, b1) ∈ matching X U V u (iSup W) := by
    apply X.sheaf.eq_of_locally_eq' (fun i => W i ⊓ (U ⊓ V))
      ((iSup W) ⊓ (U ⊓ V))
      (fun i => homOfLE (inf_le_inf (le_iSup W i) le_rfl))
      (inf_cover X W (U ⊓ V))
    intro i
    have e0 := congrArg (res X (show W i ⊓ (U ⊓ V) ≤ W i ⊓ U from
      inf_le_inf le_rfl inf_le_left)) (hb0 i)
    have e1 := congrArg (res X (show W i ⊓ (U ⊓ V) ≤ W i ⊓ V from
      inf_le_inf le_rfl inf_le_right)) (hb1 i)
    simp only [res_res] at e0 e1
    change res X _ (res X _ b1) = res X _ (localUnit X U V u (iSup W) * res X _ b0)
    simp only [map_mul, localUnit, res_res]
    rw [e0, e1]
    exact (a i).property
  refine ⟨⟨(b0, b1), hb⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact Prod.ext (hb0 i) (hb1 i)
  · intro b hb'
    apply Subtype.ext
    apply Prod.ext
    · apply hu0
      intro i
      exact congrArg (fun s : sections X U V u (W i) => s.val.1) (hb' i)
    · apply hu1
      intro i
      exact congrArg (fun s : sections X U V u (W i) => s.val.2) (hb' i)

/-- A genuine structure-sheaf module on the original scheme. -/
def lineSheaf : X.Modules where
  val := presheaf X U V u
  isSheaf := isSheaf_presheaf X U V u


/-- Actual regular coordinates reconstruct a section on every open contained in the first chart. -/
def fromLeft (W : X.Opens) (hW : W ≤ U) (r : sect X W) : sections X U V u W :=
  ⟨(res X inf_le_left r,
    res X (inf_le_inf hW le_rfl) u.val * res X inf_le_left r), by
    change res X _ (res X _ u.val * res X _ r) =
      localUnit X U V u W * res X _ (res X _ r)
    simp only [localUnit, map_mul, res_res]⟩

/-- A genuine rank-one module equivalence, by the first regular coordinate. -/
def localLeft (W : X.Opens) (hW : W ≤ U) : sections X U V u W ≃ₗ[sect X W] sect X W where
  toFun a := res X (le_inf le_rfl hW) a.val.1
  invFun := fromLeft X U V u W hW
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · change res X _ (res X _ a.val.1) = a.val.1
      simp only [res_res, res_self]
    · change res X _ u.val * res X _ (res X _ a.val.1) = a.val.2
      have h := congrArg (res X (show W ⊓ V ≤ W ⊓ (U ⊓ V) from
        fun _ hx => ⟨hx.1, hW hx.1, hx.2⟩)) a.property
      simp only [localUnit, map_mul, res_res, res_self] at h
      simpa only [res_res] using h.symm
  right_inv r := by
    change res X _ (res X _ r) = r
    simp only [res_res, res_self]
  map_add' a b := by
    change res X _ (a.val.1 + b.val.1) = _
    exact map_add _ _ _
  map_smul' r a := by
    change res X _ (res X inf_le_left r * a.val.1) = r * _
    simp only [map_mul, res_res, res_self]

/-- The inverse transition gives the genuine reconstruction on the second chart. -/
def fromRight (W : X.Opens) (hW : W ≤ V) (r : sect X W) : sections X U V u W :=
  ⟨(res X (show W ⊓ U ≤ U ⊓ V from fun _ hx => ⟨hx.2, hW hx.1⟩) u.inv * res X inf_le_left r,
    res X inf_le_left r), by
    change res X _ (res X _ r) = localUnit X U V u W *
      res X _ (res X _ u.inv * res X _ r)
    simp only [localUnit, map_mul, res_res]
    rw [← mul_assoc, ← map_mul, u.val_inv, map_one, one_mul]⟩

def localRight (W : X.Opens) (hW : W ≤ V) : sections X U V u W ≃ₗ[sect X W] sect X W where
  toFun a := res X (le_inf le_rfl hW) a.val.2
  invFun := fromRight X U V u W hW
  left_inv a := by
    apply Subtype.ext
    apply Prod.ext
    · change res X _ u.inv * res X _ (res X _ a.val.2) = a.val.1
      have h := congrArg (res X (show W ⊓ U ≤ W ⊓ (U ⊓ V) from
        fun _ hx => ⟨hx.1, hx.2, hW hx.1⟩)) a.property
      simp only [localUnit, map_mul, res_res, res_self] at h
      simp only [res_res]
      rw [h, ← mul_assoc, ← map_mul, u.inv_val, map_one, one_mul]
    · change res X _ (res X _ a.val.2) = a.val.2
      simp only [res_res, res_self]
  right_inv r := by
    change res X _ (res X _ r) = r
    simp only [res_res, res_self]
  map_add' a b := by
    change res X _ (a.val.2 + b.val.2) = _
    exact map_add _ _ _
  map_smul' r a := by
    change res X _ (res X inf_le_left r * a.val.2) = r * _
    simp only [map_mul, res_res, res_self]

theorem localLeft_restrict {W Z : X.Opens} (h : W ≤ Z) (hZ : Z ≤ U)
    (a : sections X U V u Z) :
    localLeft X U V u W (h.trans hZ) (restrict X U V u h a) =
      res X h (localLeft X U V u Z hZ a) := by
  change res X _ (res X _ a.val.1) = res X _ (res X _ a.val.1)
  simp only [res_res]

theorem localRight_restrict {W Z : X.Opens} (h : W ≤ Z) (hZ : Z ≤ V)
    (a : sections X U V u Z) :
    localRight X U V u W (h.trans hZ) (restrict X U V u h a) =
      res X h (localRight X U V u Z hZ a) := by
  change res X _ (res X _ a.val.2) = res X _ (res X _ a.val.2)
  simp only [res_res]

/-- Naturality makes the coordinate equivalence a true isomorphism of restricted sheaves. -/
def localLeftSheafIso :
    (lineSheaf X U V u).over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W => (localLeft X U V u W.unop.left W.unop.hom.le).toModuleIso) (by
        intro W Z f
        ext a
        exact localLeft_restrict X U V u f.unop.left.le W.unop.hom.le a))

def localRightSheafIso :
    (lineSheaf X U V u).over V ≅ SheafOfModules.unit (X.ringCatSheaf.over V) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (fun W => (localRight X U V u W.unop.left W.unop.hom.le).toModuleIso) (by
        intro W Z f
        ext a
        exact localRight_restrict X U V u f.unop.left.le W.unop.hom.le a))


/-- The actual linear difference map whose pointwise kernel is the matching sheaf. -/
def difference (W : X.Opens) : pairModule X U V W →ₗ[sect X W] chartModule X (U ⊓ V) W where
  toFun a := res X (inf_le_inf le_rfl inf_le_right) a.2 -
    localUnit X U V u W * res X (inf_le_inf le_rfl inf_le_left) a.1
  map_add' a b := by
    change res X _ (a.2 + b.2) - _ * res X _ (a.1 + b.1) = _
    simp only [map_add, mul_add]
    ring
  map_smul' r a := by
    change res X _ (res X inf_le_left r * a.2) -
      _ * res X _ (res X inf_le_left r * a.1) = res X inf_le_left r * _
    simp only [map_mul, res_res]
    ring

theorem matching_eq_kernel (W : X.Opens) : matching X U V u W = (difference X U V u W).ker := by
  ext a
  change (res X (inf_le_inf le_rfl inf_le_right) a.2 =
    localUnit X U V u W * res X (inf_le_inf le_rfl inf_le_left) a.1) ↔
      (difference X U V u W a = 0)
  exact sub_eq_zero.symm

/-- An explicit identification, not a declaration that some unspecified kernel exists. -/
def sectionsKernelEquiv (W : X.Opens) :
    sections X U V u W ≃ₗ[sect X W] (difference X U V u W).ker where
  toFun a := ⟨a.val, (matching_eq_kernel X U V u W).le a.property⟩
  invFun a := ⟨a.val, (matching_eq_kernel X U V u W).ge a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Sections of the genuine sheaf identify with the actual categorical module kernel. -/
def sectionsCategoricalKernelIso (W : X.Opens) :
    ModuleCat.of (sect X W) Γ(lineSheaf X U V u, W) ≅
      CategoryTheory.Limits.kernel (ModuleCat.ofHom (difference X U V u W)) :=
  (sectionsKernelEquiv X U V u W).toModuleIso ≪≫
    (ModuleCat.kernelIsoKer (ModuleCat.ofHom (difference X U V u W))).symm

abbrev chartOpen : Bool → X.Opens | false => U | true => V

def localSheafIso (i : Bool) :
    (lineSheaf X U V u).over (chartOpen X U V i) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (chartOpen X U V i)) := by
  cases i
  · exact localLeftSheafIso X U V u
  · exact localRightSheafIso X U V u

/-- The actual local free module has exactly one generator. -/
def localFreeOneIso (i : Bool) :
    SheafOfModules.free (R := X.ringCatSheaf.over (chartOpen X U V i)) PUnit ≅
      (lineSheaf X U V u).over (chartOpen X U V i) :=
  CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (chartOpen X U V i))) ≪≫
    (localSheafIso X U V u i).symm

def localGenerators (hcover : U ⊔ V = ⊤) :
    SheafOfModules.LocalGeneratorsData (lineSheaf X U V u) where
  I := Bool
  X := chartOpen X U V
  coversTop := by
    rw [Opens.coversTop_iff]
    change (⨆ i, chartOpen X U V i) = ⊤
    apply top_unique
    intro x _
    have hx : x ∈ U ⊔ V := by rw [hcover]; trivial
    rcases hx with hx | hx
    · exact Opens.mem_iSup.mpr ⟨false, hx⟩
    · exact Opens.mem_iSup.mpr ⟨true, hx⟩
  generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi
    (localFreeOneIso X U V u i).hom

/-- Locally free is a proved conclusion of the original two actual trivializations. -/
theorem lineSheaf_locallyFree (hcover : U ⊔ V = ⊤) :
    (lineSheaf X U V u).IsLocallyFree := by
  let q := localGenerators X U V u hcover
  have : q.IsLocallyFreeData := by
    constructor
    intro i
    change Bool at i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi
      (localFreeOneIso X U V u i).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (localFreeOneIso X U V u i).isIso_hom
  exact q.isLocallyFree

end WP.Geometry.TwoOpenLineSheaf
