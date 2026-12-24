import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.CategoryTheory.Sites.LocalProperties
import Papers.WP.Proof.Geometry.Node.ThreeChartLineSheafPullbackIsomorphism

/-! Glue the actual unit sheaves of an open cover along the supplied
transition sections of the original structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev ringRes {U V : X.Opens} (h : V ≤ U) : Γ(X, U) ⟶ Γ(X, V) :=
  X.presheaf.map (homOfLE h).op

@[simp] private theorem ringRes_trans {U V W : X.Opens} (h : V ≤ U) (k : W ≤ V)
    (x : Γ(X, U)) : ringRes k (ringRes h x) = ringRes (k.trans h) x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

@[simp] private theorem ringRes_self {U : X.Opens} (x : Γ(X, U)) :
    ringRes (le_refl U) x = x := by
  change X.presheaf.map ((𝟙 U).op) x = x
  simp

private abbrev window (V : X.Opens) (i : ι) := V ⊓ O i
private abbrev overlap (V : X.Opens) (i j : ι) := V ⊓ (O i ⊓ O j)

private theorem overlap_le_window_left (V : X.Opens) (i j : ι) :
    overlap O V i j ≤ window O V i := inf_le_inf_left _ inf_le_left

private theorem overlap_le_window_right (V : X.Opens) (i j : ι) :
    overlap O V i j ≤ window O V j := inf_le_inf_left _ inf_le_right

local instance windowModule (V : X.Opens) (i : ι) :
    Module Γ(X, V) Γ(X, window O V i) :=
  Module.compHom _ (ringRes (inf_le_left : window O V i ≤ V)).hom

private theorem window_smul (V : X.Opens) (i : ι) (r : Γ(X, V)) (x : Γ(X, window O V i)) :
    r • x = ringRes (inf_le_left : window O V i ≤ V) r * x := rfl

private def gluedLineSectionModule (V : X.Opens) :
    Submodule Γ(X, V) (∀ i, Γ(X, window O V i)) where
  carrier := {x | ∀ i j,
    ringRes (overlap_le_window_left O V i j) (x i) =
      ringRes (inf_le_right : overlap O V i j ≤ O i ⊓ O j) (u i j) *
        ringRes (overlap_le_window_right O V i j) (x j)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j
    change ringRes _ (a i + b i) = ringRes _ (u i j) * ringRes _ (a j + b j)
    rw [map_add, map_add, mul_add, ha i j, hb i j]
  smul_mem' := by
    intro r x hx i j
    change ringRes _ (r • x i) = ringRes _ (u i j) * ringRes _ (r • x j)
    simp only [window_smul O, map_mul, ringRes_trans]
    rw [hx i j]
    ac_rfl

private def gluedLineRestrict {V W : X.Opens} (h : W ≤ V) :
    gluedLineSectionModule O u V →ₛₗ[(ringRes h).hom] gluedLineSectionModule O u W where
  toFun t :=
    ⟨fun i => ringRes (inf_le_inf_right (O i) h) (t.val i), by
      intro i j
      let k : overlap O W i j ≤ overlap O V i j := inf_le_inf_right _ h
      simpa only [map_mul, ringRes_trans] using
        congrArg (ringRes k) (t.property i j)⟩
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact (ringRes (inf_le_inf_right (O i) h)).hom.map_add (a.val i) (b.val i)
  map_smul' r t := by
    apply Subtype.ext
    funext i
    change ringRes (inf_le_inf_right (O i) h) (r • t.val i) =
      ringRes h r • ringRes (inf_le_inf_right (O i) h) (t.val i)
    simp only [window_smul O, map_mul, ringRes_trans]

private def gluedLinePresheaf : X.PresheafOfModules where
  obj V := ModuleCat.of _ (gluedLineSectionModule O u V.unop)
  map h := (ModuleCat.semilinearMapAddEquiv _ _ _)
    (gluedLineRestrict O u (leOfHom h.unop))
  map_id V := by
    apply ModuleCat.hom_ext
    ext t
    apply Subtype.ext
    funext i
    exact ringRes_self (t.val i)
  map_comp f g := by
    apply ModuleCat.hom_ext
    ext t
    apply Subtype.ext
    funext i
    exact (ringRes_trans _ _ (t.val i)).symm

set_option maxHeartbeats 1250000 in
-- Each component is glued on a different intersected cover.
private theorem gluedLinePresheaf_isSheaf :
    TopCat.Presheaf.IsSheaf (X := X.carrier) (gluedLinePresheaf O u).presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
  intro κ U sections hs
  let V := iSup U
  let t (k : κ) : gluedLineSectionModule O u (U k) := sections k
  have hParts (i : ι) :
      ∃ a : Γ(X, window O V i), ∀ k, ringRes
        (inf_le_inf_right (O i) (le_iSup U k)) a = (t k).val i := by
    let W k := window O (U k) i
    have hcover : window O V i ≤ iSup W := (iSup_inf_eq U (O i)).le
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W (fun k => (t k).val i) := by
      intro a b
      have hab : gluedLineRestrict O u (inf_le_left : U a ⊓ U b ≤ U a) (t a) =
          gluedLineRestrict O u (inf_le_right : U a ⊓ U b ≤ U b) (t b) := hs a b
      have hsubset : W a ⊓ W b ≤ window O (U a ⊓ U b) i := by
        refine le_inf (le_inf ?_ ?_) ?_
        · exact inf_le_left.trans inf_le_left
        · exact inf_le_right.trans inf_le_left
        · exact inf_le_left.trans inf_le_right
      have h := congrArg (fun z => ringRes hsubset (z.val i)) hab
      change ringRes (show W a ⊓ W b ≤ W a from inf_le_left) ((t a).val i) =
        ringRes (show W a ⊓ W b ≤ W b from inf_le_right) ((t b).val i)
      simpa only [gluedLineRestrict, LinearMap.coe_mk, AddHom.coe_mk, ringRes_trans] using h
    obtain ⟨a, ha, _⟩ := X.sheaf.existsUnique_gluing' W (window O V i)
      (fun k => homOfLE (inf_le_inf_right (O i) (le_iSup U k))) hcover _ hcompat
    exact ⟨a, ha⟩
  choose a ha using hParts
  have hGlue : a ∈ gluedLineSectionModule O u V := by
    intro i j
    let W k := overlap O (U k) i j
    have hcover : overlap O V i j ≤ iSup W := (iSup_inf_eq U (O i ⊓ O j)).le
    apply X.sheaf.eq_of_locally_eq' W _ (fun k =>
      homOfLE (inf_le_inf_right (O i ⊓ O j) (le_iSup U k))) hcover
    intro k
    have h := (t k).property i j
    have hLeft := congrArg (ringRes (overlap_le_window_left O (U k) i j)) (ha i k)
    have hRight := congrArg (ringRes (overlap_le_window_right O (U k) i j)) (ha j k)
    change ringRes _ (ringRes (overlap_le_window_left O V i j) (a i)) =
      ringRes _ (ringRes (inf_le_right : overlap O V i j ≤ O i ⊓ O j) (u i j) *
        ringRes (overlap_le_window_right O V i j) (a j))
    simp only [map_mul, ringRes_trans] at hLeft hRight ⊢
    exact hLeft.trans (h.trans (congrArg (ringRes _ (u i j) * ·) hRight.symm))
  refine ⟨⟨a, hGlue⟩, ?_, ?_⟩
  · intro k
    apply Subtype.ext
    funext i
    exact ha i k
  · intro b hb
    apply Subtype.ext
    funext i
    let W k := window O (U k) i
    have hcover : window O V i ≤ iSup W := (iSup_inf_eq U (O i)).le
    apply X.sheaf.eq_of_locally_eq' W _ (fun k =>
      homOfLE (inf_le_inf_right (O i) (le_iSup U k))) hcover
    intro k
    exact (congrArg (fun z => z.val i) (hb k)).trans (ha i k).symm

/-- Compatible section tuples on intersections form an actual module
sheaf for the structure sheaf of the same scheme. -/
def actualZariskiGluedLine : X.Modules :=
  ⟨gluedLinePresheaf O u, gluedLinePresheaf_isSheaf O u⟩

variable
  (diag : ∀ i, ringRes (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let T := O i ⊓ (O j ⊓ O k)
    ringRes (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (u i j) *
      ringRes (show T ≤ O j ⊓ O k from inf_le_right) (u j k) =
      ringRes (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (u i k))

private def gluedLineSectionProjection {V : X.Opens} {i : ι} (h : V ≤ O i)
    (t : gluedLineSectionModule O u V) : Γ(X, V) :=
  ringRes (le_inf le_rfl h) (t.val i)

include cocycle in
private def gluedLineSectionOfFrame {V : X.Opens} {i : ι} (h : V ≤ O i)
    (x : Γ(X, V)) : gluedLineSectionModule O u V :=
  ⟨fun j => ringRes (le_inf inf_le_right (inf_le_left.trans h)) (u j i) *
    ringRes (inf_le_left : window O V j ≤ V) x, by
    intro j k
    let T := O j ⊓ (O k ⊓ O i)
    have hT : overlap O V j k ≤ T := by
      refine le_inf (inf_le_right.trans inf_le_left) (le_inf ?_ ?_)
      · exact inf_le_right.trans inf_le_right
      · exact inf_le_left.trans h
    have hJK : T ≤ O j ⊓ O k :=
      le_inf inf_le_left (inf_le_right.trans inf_le_left)
    have hKI : T ≤ O k ⊓ O i := inf_le_right
    have hJI : T ≤ O j ⊓ O i := le_inf inf_le_left (inf_le_right.trans inf_le_right)
    have hu := congrArg (fun z : Γ(X, T) => ringRes hT z) (cocycle j k i)
    change ringRes hT (ringRes hJK (u j k) * ringRes hKI (u k i)) =
      ringRes hT (ringRes hJI (u j i)) at hu
    rw [map_mul, ringRes_trans, ringRes_trans, ringRes_trans] at hu
    simp only [map_mul, ringRes_trans]
    rw [← hu, mul_assoc]⟩

include diag cocycle in
private def gluedLineSectionFrame {V : X.Opens} {i : ι} (h : V ≤ O i) :
    gluedLineSectionModule O u V ≃ₗ[Γ(X, V)] Γ(X, V) where
  toFun := gluedLineSectionProjection O u h
  invFun := gluedLineSectionOfFrame O u cocycle h
  left_inv t := by
    apply Subtype.ext
    funext j
    have hW : window O V j ≤ overlap O V j i :=
      le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans h))
    have hj := congrArg (ringRes hW) (t.property j i)
    change ringRes _ (u j i) * ringRes _ (ringRes _ (t.val i)) = t.val j
    simp only [map_mul, ringRes_trans] at hj ⊢
    simpa only [ringRes_self] using hj.symm
  right_inv x := by
    have hdiag := congrArg (ringRes h) (diag i)
    dsimp [gluedLineSectionProjection, gluedLineSectionOfFrame]
    simp only [map_mul, ringRes_trans, ringRes_self, map_one] at hdiag ⊢
    rw [hdiag, one_mul]
  map_add' x y := (ringRes (le_inf le_rfl h)).hom.map_add (x.val i) (y.val i)
  map_smul' r t := by
    change ringRes (le_inf le_rfl h) (r • t.val i) = r * gluedLineSectionProjection O u h t
    simp only [gluedLineSectionProjection, window_smul O, map_mul, ringRes_trans, ringRes_self]

include diag cocycle in
/-- On the actual chosen open, the corresponding component of a
compatible tuple is a frame for the glued sheaf. -/
def actualZariskiGluedLine_overFrame (i : ι) :
    (actualZariskiGluedLine O u).over (O i) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (O i)) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V =>
    (gluedLineSectionFrame O u diag cocycle (leOfHom V.unop.hom)).toModuleIso) ?_
  intro V W f
  apply ModuleCat.hom_ext
  ext t
  change ringRes _ (ringRes _ (t.val i)) = ringRes _ (ringRes _ (t.val i))
  simp only [ringRes_trans]

include diag cocycle in
/-- On each original overlap, the two actual chart frames have the
supplied transition section. -/
theorem actualZariskiGluedLine_overFrame_transition {V : X.Opens} {i j : ι}
    (hi : V ≤ O i) (hj : V ≤ O j) (t : Γ(actualZariskiGluedLine O u, V)) :
    (show Γ(X, V) from
      (actualZariskiGluedLine_overFrame O u diag cocycle i).hom.val.app
        (op (Over.mk (homOfLE hi))) t) =
      ringRes (le_inf hi hj) (u i j) * (show Γ(X, V) from
        (actualZariskiGluedLine_overFrame O u diag cocycle j).hom.val.app
          (op (Over.mk (homOfLE hj))) t) := by
  let s : gluedLineSectionModule O u V := t
  change ringRes (le_inf le_rfl hi) (s.val i) =
    ringRes (le_inf hi hj) (u i j) * ringRes (le_inf le_rfl hj) (s.val j)
  have hV : V ≤ overlap O V i j := le_inf le_rfl (le_inf hi hj)
  simpa only [map_mul, ringRes_trans] using congrArg (ringRes hV) (s.property i j)

include diag cocycle in
/-- The actual sections of a glued line on any subopen of a frame
are represented by the frame coefficient on that same subopen. -/
def actualZariskiGluedLine_sectionFrame {V : X.Opens} {i : ι} (h : V ≤ O i) :
    Γ(actualZariskiGluedLine O u, V) ≃ₗ[Γ(X, V)] Γ(X, V) :=
  gluedLineSectionFrame O u diag cocycle h

include diag cocycle in
/-- The concrete section frame commutes with the original restriction. -/
theorem actualZariskiGluedLine_sectionFrame_restrict {V W : X.Opens} {i : ι}
    (h : V ≤ O i) (k : W ≤ V) (t : Γ(actualZariskiGluedLine O u, V)) :
    actualZariskiGluedLine_sectionFrame O u diag cocycle (k.trans h)
      ((actualZariskiGluedLine O u).val.presheaf.map (homOfLE k).op t) =
        ringRes k (actualZariskiGluedLine_sectionFrame O u diag cocycle h t) := by
  let s : gluedLineSectionModule O u V := t
  change ringRes _ (ringRes _ (s.val i)) = ringRes _ (ringRes _ (s.val i))
  simp only [ringRes_trans]

include diag cocycle in
/-- Two frames express the same original section by the genuine
transition coefficient on their common subopen. -/
theorem actualZariskiGluedLine_sectionFrame_transition {V : X.Opens} {i j : ι}
    (hi : V ≤ O i) (hj : V ≤ O j) (t : Γ(actualZariskiGluedLine O u, V)) :
    actualZariskiGluedLine_sectionFrame O u diag cocycle hi t =
      ringRes (le_inf hi hj) (u i j) * actualZariskiGluedLine_sectionFrame O u diag cocycle hj t :=
  actualZariskiGluedLine_overFrame_transition O u diag cocycle hi hj t

include diag cocycle in
/-- A covering family of the normalized original transition sections
glues to an actual locally free line on the original scheme. -/
theorem actualZariskiGluedLine_locallyFree (hcover : iSup O = ⊤) :
    (actualZariskiGluedLine O u).IsLocallyFree := by
  let N := actualZariskiGluedLine O u
  let freeOne (i : ι) : SheafOfModules.free (R := X.ringCatSheaf.over (O i)) PUnit ≅
      N.over (O i) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (O i))) ≪≫
      (actualZariskiGluedLine_overFrame O u diag cocycle i).symm
  let q : SheafOfModules.LocalGeneratorsData N :=
    { I := ι
      X := O
      coversTop := (Opens.coversTop_iff X O).mpr hcover
      generators i := (SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne i).hom }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro i
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne i).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (freeOne i).isIso_hom
  exact q.isLocallyFree


section Subcover

variable {κ : Type} (r : κ → ι)

private abbrev subcoverOpen (k : κ) := O (r k)
private abbrev subcoverTransition (k l : κ) := u (r k) (r l)

private def gluedLineSubcoverSection (V : X.Opens) :
    gluedLineSectionModule O u V →ₗ[Γ(X, V)]
      gluedLineSectionModule (subcoverOpen O r) (subcoverTransition O u r) V where
  toFun t := ⟨fun k => t.val (r k), fun k l => t.property (r k) (r l)⟩
  map_add' x y := by apply Subtype.ext; rfl
  map_smul' a x := by apply Subtype.ext; rfl

/-- Forget the charts outside a selected subfamily in every compatible section tuple. -/
def actualZariskiGluedLine_subcoverHom :
    actualZariskiGluedLine O u ⟶
      actualZariskiGluedLine (subcoverOpen O r) (subcoverTransition O u r) :=
  (SheafOfModules.fullyFaithfulForget _).preimage
    { app := fun V => ModuleCat.ofHom (gluedLineSubcoverSection O u r V.unop)
      naturality := by
        intro V W f
        apply ModuleCat.hom_ext
        ext t
        apply Subtype.ext
        rfl }

include diag cocycle in
/-- The subfamily comparison is the identity in the two frames over each selected chart. -/
theorem actualZariskiGluedLine_subcoverHom_overFrame (k : κ) :
    (SheafOfModules.overFunctor X.ringCatSheaf (O (r k))).map
      (actualZariskiGluedLine_subcoverHom O u r) ≫
    (actualZariskiGluedLine_overFrame (subcoverOpen O r) (subcoverTransition O u r)
      (fun l => diag (r l)) (fun l m n => cocycle (r l) (r m) (r n)) k).hom =
    (actualZariskiGluedLine_overFrame O u diag cocycle (r k)).hom := by
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  ext t
  rfl

include diag cocycle in
/-- The coefficient of a section in a selected frame is unchanged by
the chart-selection map on any common subopen. -/
theorem actualZariskiGluedLine_subcoverHom_sectionFrame {V : X.Opens} (k : κ)
    (h : V ≤ O (r k)) (t : Γ(actualZariskiGluedLine O u, V)) :
    actualZariskiGluedLine_sectionFrame (subcoverOpen O r) (subcoverTransition O u r)
        (fun l => diag (r l)) (fun l m n => cocycle (r l) (r m) (r n)) (i := k) h
        ((actualZariskiGluedLine_subcoverHom O u r).val.app (op V) t) =
      actualZariskiGluedLine_sectionFrame O u diag cocycle h t := rfl

include diag cocycle in
private theorem gluedLineSubcover_isIso (hcover : iSup (subcoverOpen O r) = ⊤) :
    IsIso (actualZariskiGluedLine_subcoverHom O u r) := by
  let t := actualZariskiGluedLine_subcoverHom O u r
  have hOver (k : κ) : IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (O (r k))).map t) := by
    let e := actualZariskiGluedLine_overFrame (subcoverOpen O r) (subcoverTransition O u r)
      (fun l => diag (r l)) (fun l m n => cocycle (r l) (r m) (r n)) k
    have he : IsIso ((SheafOfModules.overFunctor X.ringCatSheaf (O (r k))).map t ≫ e.hom) := by
      rw [actualZariskiGluedLine_subcoverHom_overFrame O u diag cocycle r k]
      infer_instance
    exact IsIso.of_isIso_comp_right _ e.hom
  have hSheaf : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map t) := by
    apply Sheaf.isIso_of_coversTop ((Opens.coversTop_iff X (subcoverOpen O r)).mpr hcover)
    intro k
    have := hOver k
    change IsIso ((SheafOfModules.toSheaf (X.ringCatSheaf.over (O (r k)))).map
      ((SheafOfModules.overFunctor X.ringCatSheaf (O (r k))).map t))
    infer_instance
  have : IsIso ((Scheme.Modules.toPresheaf X).map t) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map t))
    infer_instance
  exact isIso_of_reflects_iso t (Scheme.Modules.toPresheaf X)

include diag cocycle in
/-- A covering subfamily with the same transition sections glues to the same line. -/
def actualZariskiGluedLine_subcoverIso (hcover : iSup (subcoverOpen O r) = ⊤) :
    actualZariskiGluedLine O u ≅
      actualZariskiGluedLine (subcoverOpen O r) (subcoverTransition O u r) := by
  let := gluedLineSubcover_isIso O u diag cocycle r hcover
  exact asIso (actualZariskiGluedLine_subcoverHom O u r)

include diag cocycle in
/-- Comparing two covering subfamilies of the same original gluing
reads its original transition on each actual common open. -/
theorem actualZariskiGluedLine_compareSubcover_sectionFrame {ν : Type} (s : ν → ι)
    (hr : iSup (subcoverOpen O r) = ⊤) (hs : iSup (subcoverOpen O s) = ⊤)
    {V : X.Opens} {i : κ} {j : ν} (hi : V ≤ O (r i)) (hj : V ≤ O (s j))
    (t : Γ(actualZariskiGluedLine (subcoverOpen O r) (subcoverTransition O u r), V)) :
    let a := actualZariskiGluedLine_subcoverIso O u diag cocycle r hr
    let b := actualZariskiGluedLine_subcoverIso O u diag cocycle s hs
    actualZariskiGluedLine_sectionFrame (subcoverOpen O s) (subcoverTransition O u s)
      (fun k => diag (s k)) (fun k l m => cocycle (s k) (s l) (s m)) (i := j) hj
      ((a.symm ≪≫ b).hom.val.app (op V) t) =
      ringRes (le_inf hj hi) (u (s j) (r i)) *
        actualZariskiGluedLine_sectionFrame (subcoverOpen O r) (subcoverTransition O u r)
          (fun k => diag (r k)) (fun k l m => cocycle (r k) (r l) (r m)) (i := i) hi t := by
  intro a b
  let z := a.inv.val.app (op V) t
  have hz : a.hom.val.app (op V) z = t :=
    congrArg (fun e => e.val.app (op V) t) a.inv_hom_id
  change gluedLineSectionProjection (subcoverOpen O s) (subcoverTransition O u s) hj
    ((actualZariskiGluedLine_subcoverHom O u s).val.app (op V) z) =
    ringRes (le_inf hj hi) (u (s j) (r i)) * _
  have eq₁ := actualZariskiGluedLine_subcoverHom_sectionFrame O u diag cocycle s j hj z
  have eq₂ := actualZariskiGluedLine_subcoverHom_sectionFrame O u diag cocycle r i hi z
  change _ = gluedLineSectionProjection O u hj z at eq₁
  change gluedLineSectionProjection (subcoverOpen O r) (subcoverTransition O u r) hi
    (a.hom.val.app (op V) z) = _ at eq₂
  rw [hz] at eq₂
  calc
    _ = gluedLineSectionProjection O u hj z := eq₁
    _ = ringRes (le_inf hj hi) (u (s j) (r i)) * gluedLineSectionProjection O u hi z :=
      actualZariskiGluedLine_sectionFrame_transition O u diag cocycle hj hi z
    _ = _ := congrArg (ringRes (le_inf hj hi) (u (s j) (r i)) * ·) eq₂.symm

include diag cocycle in
/-- Retaining two successive covering subfamilies is the same isomorphism
as retaining their composite family of charts. -/
theorem actualZariskiGluedLine_subcoverIso_comp {κ ν : Type} (r : κ → ι) (s : ν → κ)
    (h₁ : iSup (fun k => O (r k)) = ⊤) (h₂ : iSup (fun l => O (r (s l))) = ⊤) :
    actualZariskiGluedLine_subcoverIso O u diag cocycle (r ∘ s) h₂ =
      actualZariskiGluedLine_subcoverIso O u diag cocycle r h₁ ≪≫
        actualZariskiGluedLine_subcoverIso (fun k => O (r k)) (fun k l => u (r k) (r l))
          (fun k => diag (r k)) (fun k l m => cocycle (r k) (r l) (r m)) s h₂ := by
  apply Iso.ext
  rfl

/-- Equal index maps give the same tuple-selection map, including when the
target is written using two different equal indexed families. -/
theorem actualZariskiGluedLine_subcoverHom_heq {κ : Type} {r s : κ → ι} (h : r = s) :
    HEq (actualZariskiGluedLine_subcoverHom O u r) (actualZariskiGluedLine_subcoverHom O u s) := by
  subst s
  rfl

end Subcover

section OpenImmersion

variable {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]

private abbrev restrictedOpens (i : ι) : Y.Opens := f ⁻¹ᵁ O i

/-- The transition sections along a scheme morphism are the pullbacks of the
original transition sections on the preimages of their overlaps. -/
def actualZariskiGluedLine_restrictTransition (i j : ι) :
    Γ(Y, restrictedOpens O f i ⊓ restrictedOpens O f j) :=
  f.app (O i ⊓ O j) (u i j)

private theorem window_image (V : Y.Opens) (T : X.Opens) :
    f ''ᵁ (V ⊓ f ⁻¹ᵁ T) = (f ''ᵁ V) ⊓ T :=
  Opens.ext (Set.image_inter_preimage f V T)

private theorem window_le_preimage (V : Y.Opens) (T : X.Opens) :
    V ⊓ f ⁻¹ᵁ T ≤ f ⁻¹ᵁ ((f ''ᵁ V) ⊓ T) := by
  rw [f.preimage_inf, f.preimage_image_eq]

private theorem appLE_isIso_of_image_eq {T : X.Opens} {V : Y.Opens}
    (h : V ≤ f ⁻¹ᵁ T) (e : f ''ᵁ V = T) : IsIso (f.appLE T V h) := by
  subst T
  rw [← f.appIso_hom' V]
  infer_instance

private def windowRingIso (V : Y.Opens) (T : X.Opens) :
    Γ(X, (f ''ᵁ V) ⊓ T) ≅ Γ(Y, V ⊓ f ⁻¹ᵁ T) :=
  letI := appLE_isIso_of_image_eq f (window_le_preimage f V T) (window_image f V T)
  asIso (f.appLE _ _ (window_le_preimage f V T))

omit [IsOpenImmersion f] in
private theorem appLE_res {S T : X.Opens} {V W : Y.Opens}
    (h : S ≤ T) (k : W ≤ V) (hV : V ≤ f ⁻¹ᵁ T) (hW : W ≤ f ⁻¹ᵁ S)
    (a : Γ(X, T)) :
    ringRes k (f.appLE T V hV a) = f.appLE S W hW (ringRes h a) := by
  have heq : f.appLE T V hV ≫ ringRes k = ringRes h ≫ f.appLE S W hW := by
    rw [f.appLE_map, f.map_appLE]
  exact ConcreteCategory.congr_hom heq a

private theorem appLE_restrictTransition (V : Y.Opens) (i j : ι) :
    let T := O i ⊓ O j
    let W := V ⊓ f ⁻¹ᵁ T
    (windowRingIso f V T).hom (ringRes inf_le_right (u i j)) =
      ringRes (show W ≤ f ⁻¹ᵁ T from inf_le_right)
        (actualZariskiGluedLine_restrictTransition O u f i j) := by
  intro T W
  change f.appLE ((f ''ᵁ V) ⊓ T) W (window_le_preimage f V T)
      (ringRes inf_le_right (u i j)) =
    ringRes (show W ≤ f ⁻¹ᵁ T from inf_le_right) (f.app T (u i j))
  rw [f.app_eq_appLE]
  exact (appLE_res f inf_le_right inf_le_right le_rfl (window_le_preimage f V T) _).symm

private theorem windowRingIso_res {S T : X.Opens} {V W : Y.Opens}
    (h : S ≤ T) (k : W ≤ V) (a : Γ(X, (f ''ᵁ V) ⊓ T)) :
    ringRes (inf_le_inf k (f.preimage_mono h)) ((windowRingIso f V T).hom a) =
      (windowRingIso f W S).hom (ringRes (inf_le_inf (f.image_mono k) h) a) :=
  appLE_res f _ _ _ _ a

private theorem restrict_mem_iff (V : Y.Opens)
    (a : ∀ i, Γ(X, window O (f ''ᵁ V) i)) :
    (fun i => (windowRingIso f V (O i)).hom (a i)) ∈
      gluedLineSectionModule (restrictedOpens O f)
        (actualZariskiGluedLine_restrictTransition O u f) V ↔
    a ∈ gluedLineSectionModule O u (f ''ᵁ V) := by
  change (∀ i j, ringRes _ ((windowRingIso f V (O i)).hom (a i)) =
    ringRes _ (actualZariskiGluedLine_restrictTransition O u f i j) *
      ringRes _ ((windowRingIso f V (O j)).hom (a j))) ↔
    (∀ i j, ringRes _ (a i) = ringRes _ (u i j) * ringRes _ (a j))
  have key (i j : ι) :
      ringRes (overlap_le_window_left (restrictedOpens O f) V i j)
          ((windowRingIso f V (O i)).hom (a i)) =
        ringRes inf_le_right (actualZariskiGluedLine_restrictTransition O u f i j) *
          ringRes (overlap_le_window_right (restrictedOpens O f) V i j)
            ((windowRingIso f V (O j)).hom (a j)) ↔
      ringRes (overlap_le_window_left O (f ''ᵁ V) i j) (a i) =
        ringRes inf_le_right (u i j) *
          ringRes (overlap_le_window_right O (f ''ᵁ V) i j) (a j) := by
    let T := O i ⊓ O j
    let E := windowRingIso f V T
    let L : (f ''ᵁ V) ⊓ T ≤ (f ''ᵁ V) ⊓ O i := inf_le_inf_left _ inf_le_left
    let H : (f ''ᵁ V) ⊓ T ≤ (f ''ᵁ V) ⊓ O j := inf_le_inf_left _ inf_le_right
    let L' : V ⊓ f ⁻¹ᵁ T ≤ V ⊓ f ⁻¹ᵁ O i := inf_le_inf_left _ (f.preimage_mono inf_le_left)
    let H' : V ⊓ f ⁻¹ᵁ T ≤ V ⊓ f ⁻¹ᵁ O j := inf_le_inf_left _ (f.preimage_mono inf_le_right)
    change ringRes L' ((windowRingIso f V (O i)).hom (a i)) =
      ringRes (show V ⊓ f ⁻¹ᵁ T ≤ f ⁻¹ᵁ T from inf_le_right) (f.app T (u i j)) *
        ringRes H' ((windowRingIso f V (O j)).hom (a j)) ↔
      ringRes L (a i) = ringRes (show (f ''ᵁ V) ⊓ T ≤ T from inf_le_right) (u i j) *
        ringRes H (a j)
    have hl : ringRes L' ((windowRingIso f V (O i)).hom (a i)) = E.hom (ringRes L (a i)) :=
      windowRingIso_res f (S := T) (T := O i) (V := V) (W := V) inf_le_left le_rfl (a i)
    have hr : ringRes H' ((windowRingIso f V (O j)).hom (a j)) = E.hom (ringRes H (a j)) :=
      windowRingIso_res f (S := T) (T := O j) (V := V) (W := V) inf_le_right le_rfl (a j)
    have hu : E.hom (ringRes inf_le_right (u i j)) =
        ringRes (show V ⊓ f ⁻¹ᵁ T ≤ f ⁻¹ᵁ T from inf_le_right) (f.app T (u i j)) :=
      appLE_restrictTransition O u f V i j
    rw [hl, hr, ← hu, ← E.hom.hom.map_mul]
    exact (ConcreteCategory.bijective_of_isIso E.hom).injective.eq_iff
  exact forall_congr' (fun i => forall_congr' (key i))

private def restrictSectionAddEquiv (V : Y.Opens) :
    gluedLineSectionModule O u (f ''ᵁ V) ≃+
      gluedLineSectionModule (restrictedOpens O f)
        (actualZariskiGluedLine_restrictTransition O u f) V where
  toFun a := ⟨fun i => (windowRingIso f V (O i)).hom (a.val i),
    (restrict_mem_iff O u f V a.val).mpr a.property⟩
  invFun b :=
    ⟨fun i => (windowRingIso f V (O i)).inv (b.val i), by
      apply (restrict_mem_iff O u f V _).mp
      simpa only [Iso.inv_hom_id_apply] using b.property⟩
  left_inv a := by
    apply Subtype.ext
    funext i
    exact Iso.hom_inv_id_apply _ (a.val i)
  right_inv b := by
    apply Subtype.ext
    funext i
    exact Iso.inv_hom_id_apply _ (b.val i)
  map_add' a b := by
    apply Subtype.ext
    funext i
    exact (windowRingIso f V (O i)).hom.hom.map_add (a.val i) (b.val i)

private theorem windowRingIso_scalar (V : Y.Opens) (T : X.Opens) (a : Γ(Y, V)) :
    (windowRingIso f V T).hom (ringRes inf_le_left ((f.appIso V).inv a)) =
      ringRes inf_le_left a := by
  change f.appLE ((f ''ᵁ V) ⊓ T) (V ⊓ f ⁻¹ᵁ T) (window_le_preimage f V T)
      (ringRes inf_le_left ((f.appIso V).inv a)) = ringRes inf_le_left a
  rw [← ConcreteCategory.comp_apply, f.map_appLE, ← ConcreteCategory.comp_apply,
    f.appIso_inv_appLE]

private def restrictSectionModuleIso (V : Y.Opens) :
    ((actualZariskiGluedLine O u).restrict f).val.obj (op V) ≅
      (actualZariskiGluedLine (restrictedOpens O f)
        (actualZariskiGluedLine_restrictTransition O u f)).val.obj (op V) := by
  refine LinearEquiv.toModuleIso
    ({ __ := restrictSectionAddEquiv O u f V, map_smul' := ?_ } :
      ↑(((actualZariskiGluedLine O u).restrict f).val.obj (op V)) ≃ₗ[Γ(Y, V)]
        ↑((actualZariskiGluedLine (restrictedOpens O f)
          (actualZariskiGluedLine_restrictTransition O u f)).val.obj (op V)))
  intro r a
  apply Subtype.ext
  funext i
  let ai : Γ(X, (f ''ᵁ V) ⊓ O i) :=
    (show gluedLineSectionModule O u (f ''ᵁ V) from a).val i
  change (windowRingIso f V (O i)).hom (ringRes inf_le_left ((f.appIso V).inv r) * ai) =
    ringRes inf_le_left r * (windowRingIso f V (O i)).hom ai
  rw [map_mul, windowRingIso_scalar f]

/-- Restricting the glued module sheaf along an open immersion is
isomorphic to gluing the restricted transition sections on the inverse images. -/
def actualZariskiGluedLine_restrictIso :
    (actualZariskiGluedLine O u).restrict f ≅
      actualZariskiGluedLine (restrictedOpens O f)
        (actualZariskiGluedLine_restrictTransition O u f) := by
  apply (SheafOfModules.fullyFaithfulForget _).preimageIso
  refine PresheafOfModules.isoMk (fun V => restrictSectionModuleIso O u f V.unop) ?_
  intro V W h
  apply ModuleCat.hom_ext
  ext a
  apply Subtype.ext
  funext i
  change
    (windowRingIso f W.unop (O i)).hom
      (ringRes (inf_le_inf_right _ (f.image_mono (leOfHom h.unop))) (a.val i)) =
    ringRes (inf_le_inf_right _ (leOfHom h.unop)) ((windowRingIso f V.unop (O i)).hom (a.val i))
  exact (windowRingIso_res f le_rfl (leOfHom h.unop) (a.val i)).symm

/-- Restricting along an open immersion commutes with retaining a subfamily of charts. -/
theorem actualZariskiGluedLine_restrictIso_subcover {κ : Type} (r : κ → ι) :
    (Scheme.Modules.restrictFunctor f).map (actualZariskiGluedLine_subcoverHom O u r) ≫
        (actualZariskiGluedLine_restrictIso (fun k => O (r k)) (fun k l => u (r k) (r l)) f).hom =
      (actualZariskiGluedLine_restrictIso O u f).hom ≫
        actualZariskiGluedLine_subcoverHom (restrictedOpens O f)
          (actualZariskiGluedLine_restrictTransition O u f) r := by
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  ext a
  apply Subtype.ext
  rfl

end OpenImmersion

section Pullback

open WP.Geometry.ThreeChartLineSheaf (sourceOpen openChartMap openChartMap_triangle
  openPushforwardIso restrictedCoefficient restrictPullbackIso restrictPullbackIso_adjunction
  isIso_of_scheme_restrictions)

variable {Y : Scheme.{0}} (f : Y ⟶ X)

private abbrev pullbackTransition :
    ∀ i j, Γ(Y, restrictedOpens O f i ⊓ restrictedOpens O f j) :=
  actualZariskiGluedLine_restrictTransition O u f

private theorem app_res_preimage {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) :
    ringRes (f.preimage_mono h) (f.app V a) = f.app W (ringRes h a) :=
  (ConcreteCategory.congr_hom (f.naturality (homOfLE h).op) a).symm

private def pullbackTuple (V : X.Opens) (a : gluedLineSectionModule O u V) :
    gluedLineSectionModule (restrictedOpens O f) (pullbackTransition O u f) (f ⁻¹ᵁ V) :=
  ⟨fun i => f.app (V ⊓ O i) (a.val i), by
    intro i j
    let T := V ⊓ (O i ⊓ O j)
    let hi : T ≤ V ⊓ O i := overlap_le_window_left O V i j
    let hj : T ≤ V ⊓ O j := overlap_le_window_right O V i j
    let h : T ≤ O i ⊓ O j := inf_le_right
    let x := a.val i
    let y := a.val j
    change ringRes (f.preimage_mono hi) (f.app (V ⊓ O i) x) =
      ringRes (f.preimage_mono h) (f.app (O i ⊓ O j) (u i j)) *
        ringRes (f.preimage_mono hj) (f.app (V ⊓ O j) y)
    rw [app_res_preimage f hi, app_res_preimage f h, app_res_preimage f hj,
      ← (f.app T).hom.map_mul]
    exact congrArg (fun z : Γ(X, T) => f.app T z) (a.property i j)⟩

/-- Apply the actual structure-sheaf map chartwise, obtaining a morphism
to the direct image of the gluer with the pulled-back transition sections. -/
def actualZariskiGluedLine_pullbackAdjoint :
    actualZariskiGluedLine O u ⟶
      (Scheme.Modules.pushforward f).obj
        (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f)) where
  val.app V := by
    let N : ModuleCat Γ(X, V.unop) :=
      ((Scheme.Modules.pushforward f).obj
        (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f))).val.obj V
    letI : Module Γ(X, V.unop) N := N.isModule
    exact ModuleCat.ofHom (Y := N)
      { toFun := pullbackTuple O u f V.unop
        map_add' := by
          intro a b
          apply Subtype.ext
          funext i
          exact (f.app (V.unop ⊓ O i)).hom.map_add (a.val i) (b.val i)
        map_smul' := by
          intro r a
          apply Subtype.ext
          funext i
          have e := app_res_preimage f (inf_le_left : V.unop ⊓ O i ≤ V.unop) r
          exact ((f.app (V.unop ⊓ O i)).hom.map_mul _ _).trans
            (congrArg (fun b : Γ(Y, f ⁻¹ᵁ (V.unop ⊓ O i)) =>
              b * (f.app (V.unop ⊓ O i)) (a.val i)) e.symm) }
  val.naturality e := by
    ext a
    apply Subtype.ext
    funext i
    exact (app_res_preimage f (inf_le_inf_right (O i) e.unop.le) (a.val i)).symm

/-- The single adjoint morphism from the actual inverse image of the
glued line to the line glued by the pulled-back transition sections. -/
def actualZariskiGluedLine_pullbackHom :
    (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O u) ⟶
      actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (actualZariskiGluedLine_pullbackAdjoint O u f)

include diag in
private theorem pullbackDiag (i : ι) :
    ringRes (show restrictedOpens O f i ≤ restrictedOpens O f i ⊓ restrictedOpens O f i from
      le_inf le_rfl le_rfl)
      (pullbackTransition O u f i i) = 1 := by
  let h : O i ≤ O i ⊓ O i := le_inf le_rfl le_rfl
  change ringRes (f.preimage_mono h) (f.app (O i ⊓ O i) (u i i)) = 1
  rw [app_res_preimage f h, diag i, map_one]

include cocycle in
private theorem pullbackCocycle (i j k : ι) :
    let T := restrictedOpens O f i ⊓ (restrictedOpens O f j ⊓ restrictedOpens O f k)
    ringRes (show T ≤ restrictedOpens O f i ⊓ restrictedOpens O f j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left)) (pullbackTransition O u f i j) *
      ringRes (show T ≤ restrictedOpens O f j ⊓ restrictedOpens O f k from inf_le_right)
        (pullbackTransition O u f j k) =
      ringRes (show T ≤ restrictedOpens O f i ⊓ restrictedOpens O f k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right)) (pullbackTransition O u f i k) := by
  let T := O i ⊓ (O j ⊓ O k)
  let hij : T ≤ O i ⊓ O j := le_inf inf_le_left (inf_le_right.trans inf_le_left)
  let hjk : T ≤ O j ⊓ O k := inf_le_right
  let hik : T ≤ O i ⊓ O k := le_inf inf_le_left (inf_le_right.trans inf_le_right)
  change ringRes (f.preimage_mono hij) (f.app (O i ⊓ O j) (u i j)) *
      ringRes (f.preimage_mono hjk) (f.app (O j ⊓ O k) (u j k)) =
    ringRes (f.preimage_mono hik) (f.app (O i ⊓ O k) (u i k))
  rw [app_res_preimage f hij, app_res_preimage f hjk, app_res_preimage f hik,
    ← (f.app T).hom.map_mul, cocycle i j k]

include diag in
/-- The literal pullback chart transitions have normalized diagonal. -/
theorem actualZariskiGluedLine_pullbackTransition_diag (i : ι) :
    ringRes (show restrictedOpens O f i ≤ restrictedOpens O f i ⊓ restrictedOpens O f i from
      le_inf le_rfl le_rfl) (pullbackTransition O u f i i) = 1 :=
  pullbackDiag O u diag f i

include cocycle in
/-- The literal pullback chart transitions satisfy the original cocycle. -/
theorem actualZariskiGluedLine_pullbackTransition_cocycle (i j k : ι) :
    let T := restrictedOpens O f i ⊓ (restrictedOpens O f j ⊓ restrictedOpens O f k)
    ringRes (show T ≤ restrictedOpens O f i ⊓ restrictedOpens O f j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left)) (pullbackTransition O u f i j) *
      ringRes (show T ≤ restrictedOpens O f j ⊓ restrictedOpens O f k from inf_le_right)
        (pullbackTransition O u f j k) =
    ringRes (show T ≤ restrictedOpens O f i ⊓ restrictedOpens O f k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right)) (pullbackTransition O u f i k) :=
  pullbackCocycle O u cocycle f i j k

include diag cocycle in
/-- Reading a pulled-back chart coefficient in the adjoint morphism
applies the actual structure-sheaf map to the original coefficient. -/
theorem actualZariskiGluedLine_pullbackAdjoint_sectionFrame {V : X.Opens} {i : ι}
    (h : V ≤ O i) (t : Γ(actualZariskiGluedLine O u, V)) :
    actualZariskiGluedLine_sectionFrame (restrictedOpens O f) (pullbackTransition O u f)
        (pullbackDiag O u diag f) (pullbackCocycle O u cocycle f)
        (f.preimage_mono h) ((actualZariskiGluedLine_pullbackAdjoint O u f).val.app (op V) t) =
      f.app V (actualZariskiGluedLine_sectionFrame O u diag cocycle h t) := by
  change ringRes (f.preimage_mono (le_inf le_rfl h))
      (f.app (V ⊓ O i) (t.val i)) = f.app V (ringRes (le_inf le_rfl h) (t.val i))
  exact app_res_preimage f (le_inf le_rfl h) (t.val i)

include diag cocycle in
/-- The tuple's normalized chart projection trivializes the actual module
restricted to that chart as an open subscheme. -/
def actualZariskiGluedLine_restrictFrame (i : ι) :
    (actualZariskiGluedLine O u).restrict (O i).ι ≅
      SheafOfModules.unit (O i).toScheme.ringCatSheaf :=
  ((Scheme.Modules.overFunctorEquiv (O i)).app _).symm ≪≫
    (Scheme.Modules.overEquiv (O i)).functor.mapIso
      (actualZariskiGluedLine_overFrame O u diag cocycle i) ≪≫
    TopologicalSpace.Opens.sheafOfModulesEquivOverUnit _ _

set_option maxHeartbeats 600000 in
-- The restricted adjunction uses the full dependent types of both open charts.
private theorem restrictedPullbackAdjoint_frame (i : ι) :
    restrictedCoefficient f (O i) (actualZariskiGluedLine O u)
        (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f))
        (actualZariskiGluedLine_pullbackAdjoint O u f) ≫
      (Scheme.Modules.pushforward (openChartMap f (O i))).map
        (actualZariskiGluedLine_restrictFrame (restrictedOpens O f) (pullbackTransition O u f)
          (pullbackDiag O u diag f) (pullbackCocycle O u cocycle f) i).hom =
    (actualZariskiGluedLine_restrictFrame O u diag cocycle i).hom ≫
      SheafOfModules.unitToPushforwardObjUnit (openChartMap f (O i)).toRingCatSheafHom := by
  apply ((Scheme.Modules.restrictAdjunction (O i).ι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, restrictedCoefficient, Equiv.apply_symm_apply]
  rw [Adjunction.homEquiv_unit]
  ext V a
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app, openPushforwardIso, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Scheme.Modules.pushforwardComp_hom_app_app,
    Scheme.Modules.pushforwardComp_inv_app_app, Scheme.Modules.pushforwardCongr_hom_app_app,
    ConcreteCategory.comp_apply, Category.comp_id, Scheme.Modules.restrict_map]
  let VX := (O i).ι ''ᵁ ((O i).ι ⁻¹ᵁ V)
  let VY := (sourceOpen f (O i)).ι ''ᵁ
    (openChartMap f (O i) ⁻¹ᵁ ((O i).ι ⁻¹ᵁ V))
  let BY := (sourceOpen f (O i)).ι ''ᵁ
    (((sourceOpen f (O i)).ι ≫ f) ⁻¹ᵁ V)
  have hX : VX ≤ O i := (O i).ι_image_le _
  have hXV : VX ≤ V := (O i).ι.image_preimage_le V
  have hY : VY ≤ restrictedOpens O f i := (sourceOpen f (O i)).ι_image_le _
  have hYB : VY ≤ BY := by
    dsimp only [VY, BY]
    rw [← Scheme.Hom.comp_preimage, openChartMap_triangle]
  have hBV : BY ≤ f ⁻¹ᵁ V := by
    change (sourceOpen f (O i)).ι ''ᵁ
      ((sourceOpen f (O i)).ι ⁻¹ᵁ (f ⁻¹ᵁ V)) ≤ f ⁻¹ᵁ V
    exact (sourceOpen f (O i)).ι.image_preimage_le _
  change gluedLineSectionProjection (restrictedOpens O f) (pullbackTransition O u f) hY
      (gluedLineRestrict (restrictedOpens O f) (pullbackTransition O u f) hYB
        (gluedLineRestrict (restrictedOpens O f) (pullbackTransition O u f) hBV
          (pullbackTuple O u f V a))) =
    (openChartMap f (O i)).app ((O i).ι ⁻¹ᵁ V)
      (gluedLineSectionProjection O u hX (gluedLineRestrict O u hXV a))
  have hYX : VY ≤ f ⁻¹ᵁ VX :=
    (f.le_resLE_preimage_iff (U := O i) (V := sourceOpen f (O i)) le_rfl
      ((O i).ι ⁻¹ᵁ V) (openChartMap f (O i) ⁻¹ᵁ ((O i).ι ⁻¹ᵁ V))).mp le_rfl
  have ef : (openChartMap f (O i)).app ((O i).ι ⁻¹ᵁ V) = f.appLE VX VY hYX := by
    have e := f.resLE_appLE (U := O i) (V := sourceOpen f (O i)) le_rfl
      ((O i).ι ⁻¹ᵁ V) (openChartMap f (O i) ⁻¹ᵁ ((O i).ι ⁻¹ᵁ V)) le_rfl
    change (openChartMap f (O i)).appLE ((O i).ι ⁻¹ᵁ V)
      (openChartMap f (O i) ⁻¹ᵁ ((O i).ι ⁻¹ᵁ V)) le_rfl = f.appLE VX VY hYX at e
    simpa only [Scheme.Hom.appLE_eq_app] using e
  rw [ef]
  change ringRes _ (ringRes _ (ringRes _ (f.app (V ⊓ O i) (a.val i)))) =
    ringRes hYX (f.app VX (ringRes _ (ringRes _ (a.val i))))
  have e := congrArg (ringRes hYX) (app_res_preimage f (le_inf hXV hX) (a.val i))
  simpa only [ringRes_trans] using e

include diag cocycle in
private def gluedLineChartPullbackIso (i : ι) :
    (Scheme.Modules.pullback (openChartMap f (O i))).obj
      ((actualZariskiGluedLine O u).restrict (O i).ι) ≅
        (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f)).restrict
        (sourceOpen f (O i)).ι := by
  letI : (Opens.map (openChartMap f (O i)).base).Final := inferInstance
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (openChartMap f (O i)).toRingCatSheafHom) := inferInstance
  exact (Scheme.Modules.pullback (openChartMap f (O i))).mapIso
      (actualZariskiGluedLine_restrictFrame O u diag cocycle i) ≪≫
    asIso (SheafOfModules.pullbackObjUnitToUnit (openChartMap f (O i)).toRingCatSheafHom) ≪≫
    (actualZariskiGluedLine_restrictFrame (restrictedOpens O f) (pullbackTransition O u f)
      (pullbackDiag O u diag f) (pullbackCocycle O u cocycle f) i).symm

include diag cocycle in
private theorem chartPullbackIso_adjunction (i : ι) :
    (Scheme.Modules.pullbackPushforwardAdjunction (openChartMap f (O i))).homEquiv _ _
      (gluedLineChartPullbackIso O u diag cocycle f i).hom =
    restrictedCoefficient f (O i) (actualZariskiGluedLine O u)
      (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f))
      (actualZariskiGluedLine_pullbackAdjoint O u f) := by
  let q := openChartMap f (O i)
  let e := actualZariskiGluedLine_restrictFrame O u diag cocycle i
  let e' := actualZariskiGluedLine_restrictFrame (restrictedOpens O f) (pullbackTransition O u f)
    (pullbackDiag O u diag f) (pullbackCocycle O u cocycle f) i
  have h := restrictedPullbackAdjoint_frame O u diag cocycle f i
  have h' : restrictedCoefficient f (O i) (actualZariskiGluedLine O u)
      (actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f))
      (actualZariskiGluedLine_pullbackAdjoint O u f) =
    e.hom ≫ SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom ≫
      (Scheme.Modules.pushforward q).map e'.inv := by
    simpa only [Functor.mapIso_inv, Category.assoc] using
      (((Scheme.Modules.pushforward q).mapIso e').eq_comp_inv).mpr h
  rw [h']
  change (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
    ((Scheme.Modules.pullback q).map e.hom ≫
      SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom ≫ e'.inv) = _
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_naturality_left]
  have hu : (Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _
        (SheafOfModules.pullbackObjUnitToUnit q.toRingCatSheafHom) =
      SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom :=
    Equiv.apply_symm_apply _ _
  rw [hu, Category.assoc]

include diag cocycle in
/-- Over every inverse-image chart, the one global adjoint comparison
agrees with the isomorphism furnished by the original normalized frames. -/
theorem actualZariskiGluedLine_pullbackHom_restrict_isIso (i : ι) :
    IsIso ((Scheme.Modules.restrictFunctor (restrictedOpens O f i).ι).map
      (actualZariskiGluedLine_pullbackHom O u f)) := by
  have h : (restrictPullbackIso f (O i)).inv.app (actualZariskiGluedLine O u) ≫
      (Scheme.Modules.restrictFunctor (restrictedOpens O f i).ι).map
        (actualZariskiGluedLine_pullbackHom O u f) =
      (gluedLineChartPullbackIso O u diag cocycle f i).hom := by
    apply ((Scheme.Modules.pullbackPushforwardAdjunction
      (openChartMap f (O i))).homEquiv _ _).injective
    rw [chartPullbackIso_adjunction O u diag cocycle f i]
    exact restrictPullbackIso_adjunction f (O i) _ _ _
  have : IsIso ((restrictPullbackIso f (O i)).inv.app (actualZariskiGluedLine O u) ≫
        (Scheme.Modules.restrictFunctor (restrictedOpens O f i).ι).map
          (actualZariskiGluedLine_pullbackHom O u f)) := by rw [h]; infer_instance
  exact IsIso.of_isIso_comp_left ((restrictPullbackIso f (O i)).inv.app _) _

include diag cocycle in
/-- The actual inverse image of the glued line along a scheme morphism
is obtained by pulling back its transition sections on the inverse-image cover. -/
def actualZariskiGluedLine_pullbackIso (hcover : iSup O = ⊤) :
    (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O u) ≅
      actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f) := by
  have hpreimageCover : iSup (restrictedOpens O f) = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have h := Opens.mem_iSup.mp (show f y ∈ iSup O from hcover ▸ Opens.mem_top (f y))
    obtain ⟨i, hi⟩ := h
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  letI := isIso_of_scheme_restrictions (actualZariskiGluedLine_pullbackHom O u f)
    (restrictedOpens O f) hpreimageCover
    (actualZariskiGluedLine_pullbackHom_restrict_isIso O u diag cocycle f)
  exact asIso (actualZariskiGluedLine_pullbackHom O u f)

/-- The adjoint pullback comparison commutes with retaining a subfamily
of the original charts. -/
theorem actualZariskiGluedLine_pullbackHom_subcover {κ : Type} (r : κ → ι) :
    (Scheme.Modules.pullback f).map (actualZariskiGluedLine_subcoverHom O u r) ≫
        actualZariskiGluedLine_pullbackHom (fun k => O (r k)) (fun k l => u (r k) (r l)) f =
      actualZariskiGluedLine_pullbackHom O u f ≫
        actualZariskiGluedLine_subcoverHom (restrictedOpens O f) (pullbackTransition O u f) r := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simp only [actualZariskiGluedLine_pullbackHom, Equiv.apply_symm_apply]
  apply (SheafOfModules.fullyFaithfulForget _).map_injective
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  ext a
  apply Subtype.ext
  rfl

include diag cocycle in
/-- A covering subfamily of the actual inverse-image charts gives the same
glued module as the full pulled-back family of transition sections. -/
def actualZariskiGluedLine_pullback_subcoverIso {κ : Type} (r : κ → ι)
    (hcover : iSup (fun k => f ⁻¹ᵁ O (r k)) = ⊤) :
    actualZariskiGluedLine (restrictedOpens O f) (pullbackTransition O u f) ≅
      actualZariskiGluedLine (fun k => f ⁻¹ᵁ O (r k))
        (fun k l => pullbackTransition O u f (r k) (r l)) :=
  actualZariskiGluedLine_subcoverIso (restrictedOpens O f) (pullbackTransition O u f)
    (pullbackDiag O u diag f) (pullbackCocycle O u cocycle f) r hcover

end Pullback

/-- Identify gluers on the same opens when the transition sections agree
under the structure-sheaf maps induced by equality of their overlap opens. -/
def actualZariskiGluedLine_congr {P : ι → X.Opens} (v : ∀ i j, Γ(X, P i ⊓ P j))
    (hOpen : ∀ i, O i = P i)
    (hTransition : ∀ i j, ringRes (inf_le_inf (hOpen i).ge (hOpen j).ge) (u i j) = v i j) :
    actualZariskiGluedLine O u ≅ actualZariskiGluedLine P v := by
  have e : O = P := funext hOpen
  subst P
  have h : u = v := by
    funext i j
    simpa only [ringRes_self] using hTransition i j
  exact eqToIso (congrArg (actualZariskiGluedLine O) h)

include diag cocycle in
/-- Transport across actual open and transition equalities preserves the
coefficient of each original frame. -/
theorem actualZariskiGluedLine_congr_sectionFrame {P : ι → X.Opens}
    (v : ∀ i j, Γ(X, P i ⊓ P j)) (hOpen : ∀ i, O i = P i)
    (hTransition : ∀ i j, ringRes (inf_le_inf (hOpen i).ge (hOpen j).ge) (u i j) = v i j)
    (diag' : ∀ i, ringRes (show P i ≤ P i ⊓ P i from le_inf le_rfl le_rfl) (v i i) = 1)
    (cocycle' : ∀ i j k,
      let T := P i ⊓ (P j ⊓ P k)
      ringRes (show T ≤ P i ⊓ P j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
          (v i j) *
        ringRes (show T ≤ P j ⊓ P k from inf_le_right) (v j k) =
        ringRes (show T ≤ P i ⊓ P k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
          (v i k))
    {V : X.Opens} {i : ι} (h : V ≤ O i) (t : Γ(actualZariskiGluedLine O u, V)) :
    actualZariskiGluedLine_sectionFrame P v diag' cocycle' (h.trans (hOpen i).le)
        ((actualZariskiGluedLine_congr O u v hOpen hTransition).hom.val.app (op V) t) =
      actualZariskiGluedLine_sectionFrame O u diag cocycle h t := by
  have e : O = P := funext hOpen
  subst P
  have e' : u = v := by
    funext i j
    simpa only [ringRes_self] using hTransition i j
  subst v
  rfl

end WP.AlgebraicGeometry
