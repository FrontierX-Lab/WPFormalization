import Papers.WP.Proof.Geometry.Node.TwoOpenUnitModuleSheaf

/-! Actual line sheaves from three open charts and ordinary unit cocycles. -/
noncomputable section
namespace WP.Geometry.ThreeChartLineSheaf
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

variable (X : Scheme.{0}) (U : Fin 3 → X.Opens)
abbrev sect (W : X.Opens) := Γ(X, W)
abbrev res {W V : X.Opens} (h : W ≤ V) : sect X V →+* sect X W :=
  TwoOpenLineSheaf.res X h

@[simp] theorem res_self (W : X.Opens) (a : sect X W) : res X le_rfl a = a :=
  TwoOpenLineSheaf.res_self X W a

@[simp] theorem res_res {W V T : X.Opens} (h : W ≤ V) (h' : V ≤ T) (a : sect X T) :
    res X h (res X h' a) = res X (h.trans h') a := TwoOpenLineSheaf.res_res X h h' a

variable (g : ∀ i j, (sect X (U i ⊓ U j))ˣ)

def unitOn (W : X.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j) : (sect X W)ˣ :=
  Units.map (res X (le_inf hi hj)) (g i j)

def multiplier (W : X.Opens) (i j : Fin 3) (hi : W ≤ U i) (hj : W ≤ U j) : sect X W :=
  (unitOn X U g W i j hi hj).val

@[simp] theorem multiplier_restrict {W V : X.Opens} (h : V ≤ W) (i j : Fin 3)
    (hi : W ≤ U i) (hj : W ≤ U j) :
    res X h (multiplier X U g W i j hi hj) =
      multiplier X U g V i j (h.trans hi) (h.trans hj) := by
  exact res_res X h (le_inf hi hj) (g i j).val

abbrev coordinatesModule (W : X.Opens) : ModuleCat (sect X W) :=
  letI : ∀ i : Fin 3, Module (sect X W) (sect X (W ⊓ U i)) := fun i =>
    Module.compHom (sect X (W ⊓ U i))
      (res X (inf_le_left : W ⊓ U i ≤ W))
  ModuleCat.of (sect X W) (∀ i : Fin 3, sect X (W ⊓ U i))

instance coordinatesModule_module (W : X.Opens) :
    Module (sect X W) (coordinatesModule X U W) := (coordinatesModule X U W).isModule

def matching (W : X.Opens) : Submodule (sect X W) (coordinatesModule X U W) where
  carrier := {a | ∀ i j,
    res X (show W ⊓ (U i ⊓ U j) ≤ W ⊓ U j from inf_le_inf le_rfl inf_le_right) (a j) =
      multiplier X U g (W ⊓ (U i ⊓ U j)) i j
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) *
        res X (inf_le_inf le_rfl inf_le_left) (a i)}
  zero_mem' := by intro i j; change res X _ 0 = _ * res X _ 0; rw [map_zero, map_zero, mul_zero]
  add_mem' := by
    intro a b ha hb i j
    change res X _ (a j + b j) = _ * res X _ (a i + b i)
    rw [map_add, map_add, ha i j, hb i j, mul_add]
  smul_mem' := by
    intro r a ha i j
    change res X _ (res X inf_le_left r * a j) =
      _ * res X _ (res X inf_le_left r * a i)
    simp only [map_mul, res_res]
    rw [ha i j]
    ring

abbrev sections (W : X.Opens) := matching X U g W

def restrict {W V : X.Opens} (h : W ≤ V) (a : sections X U g V) : sections X U g W :=
  ⟨fun i => res X (inf_le_inf h le_rfl) (a.val i), by
    intro i j
    have he := congrArg (res X (inf_le_inf h le_rfl)) (a.property i j)
    simpa only [map_mul, multiplier_restrict, res_res] using he⟩

def presheaf : PresheafOfModules.{0} X.ringCatSheaf.obj where
  obj W := ModuleCat.of (sect X W.unop) (sections X U g W.unop)
  map {W V} f := by
    let Y : ModuleCat (sect X W.unop) :=
      (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj
        (ModuleCat.of (sect X V.unop) (sections X U g V.unop))
    let : Module (sect X W.unop) Y := Y.isModule
    exact ModuleCat.ofHom (Y := Y)
      { toFun := restrict X U g f.unop.le
        map_add' := by intros; apply Subtype.ext; funext i; exact map_add _ _ _
        map_smul' := by
          intro r a
          apply Subtype.ext
          funext i
          change res X _ (res X inf_le_left r * a.val i) =
            res X inf_le_left (res X f.unop.le r) * res X _ (a.val i)
          simp only [map_mul, res_res] }
  map_id W := by
    ext a
    apply Subtype.ext
    funext i
    exact res_self X _ _
  map_comp f h := by
    ext a
    apply Subtype.ext
    funext i
    exact (res_res X _ _ _).symm

private theorem inf_cover {ι : Type} (W : ι → X.Opens) (A : X.Opens) :
    (iSup W) ⊓ A ≤ ⨆ i, W i ⊓ A := by
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx.1
  exact Opens.mem_iSup.mpr ⟨i, hi, hx.2⟩

theorem isSheaf_presheaf :
    CategoryTheory.Presheaf.IsSheaf (Opens.grothendieckTopology X)
      (presheaf X U g).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (presheaf X U g).presheaf).mpr
  intro ι W a hc
  have hcoord (l : Fin 3) (i j) :
      res X (inf_le_inf inf_le_left le_rfl) ((a i).val l) =
        res X (inf_le_inf inf_le_right le_rfl) ((a j).val l) :=
    congrArg (fun b : sections X U g (W i ⊓ W j) => b.val l) (hc i j)
  choose b hb hu using fun l : Fin 3 =>
    TwoOpenLineSheaf.glue_chart X (U l) W (fun i => (a i).val l) (hcoord l)
  have hm : b ∈ matching X U g (iSup W) := by
    intro i j
    apply X.sheaf.eq_of_locally_eq' (fun l => W l ⊓ (U i ⊓ U j))
      ((iSup W) ⊓ (U i ⊓ U j))
      (fun l => homOfLE (inf_le_inf (le_iSup W l) le_rfl)) (inf_cover X W _)
    intro l
    have ei := congrArg (res X (show W l ⊓ (U i ⊓ U j) ≤ W l ⊓ U i from
      inf_le_inf le_rfl inf_le_left)) (hb i l)
    have ej := congrArg (res X (show W l ⊓ (U i ⊓ U j) ≤ W l ⊓ U j from
      inf_le_inf le_rfl inf_le_right)) (hb j l)
    simp only [res_res] at ei ej
    change res X _ (res X _ (b j)) =
      res X _ (_ * res X _ (b i))
    simp only [map_mul, multiplier_restrict, res_res]
    rw [ei, ej]
    exact (a l).property i j
  refine ⟨⟨b, hm⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext l
    exact hb l i
  · intro b' hb'
    apply Subtype.ext
    funext l
    apply hu l
    intro i
    exact congrArg (fun s : sections X U g (W i) => s.val l) (hb' i)

def lineSheaf : X.Modules where
  val := presheaf X U g
  isSheaf := isSheaf_presheaf X U g

/-- The ordinary unit-cocycle identity, on every actual common subopen. -/
def Cocycle : Prop := ∀ (W : X.Opens) (i j k : Fin 3)
    (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k),
  unitOn X U g W i j hi hj * unitOn X U g W j k hj hk = unitOn X U g W i k hi hk

variable (hc : Cocycle X U g)
include hc

theorem unitOn_self (W : X.Opens) (i : Fin 3) (hi : W ≤ U i) :
    unitOn X U g W i i hi hi = 1 := by
  have h := hc W i i i hi hi hi
  exact mul_right_cancel (h.trans (one_mul _).symm)

def fromChart (i : Fin 3) (W : X.Opens) (hi : W ≤ U i) (r : sect X W) :
    sections X U g W :=
  ⟨fun j => multiplier X U g (W ⊓ U j) i j (inf_le_left.trans hi) inf_le_right *
    res X inf_le_left r, by
    intro j k
    change res X _ (_ * res X _ r) = _ * res X _ (_ * res X _ r)
    simp only [map_mul, multiplier_restrict, res_res]
    have he := congrArg Units.val (hc (W ⊓ (U j ⊓ U k)) i j k
      (inf_le_left.trans hi) (inf_le_right.trans inf_le_left)
      (inf_le_right.trans inf_le_right))
    simp only [Units.val_mul] at he
    change _ = (unitOn X U g _ j k _ _).val *
      ((unitOn X U g _ i j _ _).val * _)
    rw [← mul_assoc, mul_comm (unitOn X U g _ j k _ _).val, he]
    rfl⟩

def localFrame (i : Fin 3) (W : X.Opens) (hi : W ≤ U i) :
    sections X U g W ≃ₗ[sect X W] sect X W where
  toFun a := res X (le_inf le_rfl hi) (a.val i)
  invFun := fromChart X U g hc i W hi
  left_inv a := by
    apply Subtype.ext
    funext j
    change multiplier X U g (W ⊓ U j) i j _ _ *
      res X _ (res X _ (a.val i)) = a.val j
    have h := congrArg (res X (show W ⊓ U j ≤ W ⊓ (U i ⊓ U j) from
      fun _ hx => ⟨hx.1, hi hx.1, hx.2⟩)) (a.property i j)
    simpa only [map_mul, multiplier_restrict, res_res, res_self] using h.symm
  right_inv r := by
    change res X _ (_ * res X _ r) = r
    simp only [res_res, res_self, multiplier,
      unitOn_self X U g hc, Units.val_one, one_mul]
  map_add' a b := by
    change res X _ (a.val i + b.val i) = _
    exact map_add _ _ _
  map_smul' r a := by
    change res X _ (res X inf_le_left r * a.val i) = r * _
    simp only [map_mul, res_res, res_self]

theorem localFrame_restrict (i : Fin 3) {W V : X.Opens} (h : V ≤ W) (hi : W ≤ U i)
    (a : sections X U g W) :
    localFrame X U g hc i V (h.trans hi) (restrict X U g h a) =
      res X h (localFrame X U g hc i W hi a) := by
  change res X _ (res X _ (a.val i)) = res X _ (res X _ (a.val i))
  simp only [res_res]

def localSheafIso (i : Fin 3) :
    (lineSheaf X U g).over (U i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (U i)) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W =>
      (localFrame X U g hc i W.unop.left W.unop.hom.le).toModuleIso) (by
        intro W V f
        ext a
        exact localFrame_restrict X U g hc i f.unop.left.le W.unop.hom.le a))

def localFreeOneIso (i : Fin 3) :
    SheafOfModules.free (R := X.ringCatSheaf.over (U i)) PUnit ≅
      (lineSheaf X U g).over (U i) :=
  CategoryTheory.Limits.coproductUniqueIso
      (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (U i))) ≪≫
    (localSheafIso X U g hc i).symm

variable (hcover : iSup U = ⊤)
include hcover

def localGenerators : SheafOfModules.LocalGeneratorsData (lineSheaf X U g) where
  I := Fin 3
  X := U
  coversTop := by rw [Opens.coversTop_iff]; exact hcover
  generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi
    (localFreeOneIso X U g hc i).hom

theorem lineSheaf_locallyFree : (lineSheaf X U g).IsLocallyFree := by
  let q := localGenerators X U g hc hcover
  have : q.IsLocallyFreeData := by
    constructor
    intro i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi
      (localFreeOneIso X U g hc i).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (localFreeOneIso X U g hc i).isIso_hom
  exact q.isLocallyFree

end WP.Geometry.ThreeChartLineSheaf
