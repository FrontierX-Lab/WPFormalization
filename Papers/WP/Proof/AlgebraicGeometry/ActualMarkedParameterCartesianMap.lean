import Papers.WP.Proof.AlgebraicGeometry.StableMarkedPseudofunctorDescentProjections
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedIsomorphismSheaf

/-! Restricting the original total-space map along a point of its parameter scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace WP.AlgebraicGeometry.MarkedCurves.MarkedParameter

variable {S X Y : Scheme.{0}} {P T V : Over S} (p : X ⟶ S) (q : Y ⟶ S)
    (f : T ⟶ P) (k : V ⟶ T)

/-- The original change of total scheme between the two actual pullbacks. -/
abbrev restriction : pullback p T.hom ⟶ pullback p P.hom :=
  markedCartesianRestriction p P.hom f.left T.hom (Over.w f)

@[reassoc]
theorem restriction_fst : restriction p f ≫ pullback.fst p P.hom = pullback.fst p T.hom :=
  markedCartesianRestriction_fst _ _ _ _ _

@[reassoc]
theorem restriction_snd :
    restriction p f ≫ pullback.snd p P.hom = pullback.snd p T.hom ≫ f.left :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem restriction_comp : restriction p k ≫ restriction p f = restriction p (k ≫ f) := by
  apply pullback.hom_ext
  · rw [Category.assoc, restriction_fst, restriction_fst, restriction_fst]
  · rw [Category.assoc, restriction_snd, restriction_snd_assoc, restriction_snd,
      Over.comp_left]

private def restrictedHom (a : pullback p P.hom ⟶ pullback q P.hom)
    (ha : a ≫ pullback.snd q P.hom = pullback.snd p P.hom) :
    pullback p T.hom ⟶ pullback q T.hom :=
  pullback.lift (restriction p f ≫ a ≫ pullback.fst q P.hom) (pullback.snd p T.hom) (by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc a,
      ha, ← Category.assoc, restriction_snd, Category.assoc, Over.w])

private theorem restrictedHom_fst (a : pullback p P.hom ⟶ pullback q P.hom)
    (ha : a ≫ pullback.snd q P.hom = pullback.snd p P.hom) :
    restrictedHom p q f a ha ≫ pullback.fst q T.hom =
      restriction p f ≫ a ≫ pullback.fst q P.hom :=
  pullback.lift_fst _ _ _

private theorem restrictedHom_snd (a : pullback p P.hom ⟶ pullback q P.hom)
    (ha : a ≫ pullback.snd q P.hom = pullback.snd p P.hom) :
    restrictedHom p q f a ha ≫ pullback.snd q T.hom = pullback.snd p T.hom :=
  pullback.lift_snd _ _ _

private theorem restrictedHom_natural (a : pullback p P.hom ⟶ pullback q P.hom)
    (ha : a ≫ pullback.snd q P.hom = pullback.snd p P.hom) :
    restrictedHom p q f a ha ≫ restriction q f = restriction p f ≫ a := by
  apply pullback.hom_ext
  · rw [Category.assoc, restriction_fst, restrictedHom_fst, Category.assoc]
  · rw [Category.assoc, Category.assoc, ha, restriction_snd, restriction_snd,
      ← Category.assoc, restrictedHom_snd]

private theorem restrictedHom_comp_id (a : pullback p P.hom ⟶ pullback q P.hom)
    (b : pullback q P.hom ⟶ pullback p P.hom)
    (ha : a ≫ pullback.snd q P.hom = pullback.snd p P.hom)
    (hb : b ≫ pullback.snd p P.hom = pullback.snd q P.hom) (h : a ≫ b = 𝟙 _) :
    restrictedHom p q f a ha ≫ restrictedHom q p f b hb = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, restrictedHom_fst, ← Category.assoc, restrictedHom_natural,
      Category.assoc, ← Category.assoc a, h, Category.id_comp, restriction_fst, Category.id_comp]
  · rw [Category.assoc, restrictedHom_snd, restrictedHom_snd, Category.id_comp]

variable (a : pullback p P.hom ≅ pullback q P.hom)
    (ha : a.hom ≫ pullback.snd q P.hom = pullback.snd p P.hom)

/-- Pull back the unmarked isomorphism to the original Cartesian models of both families. -/
def restrictedIso : pullback p T.hom ≅ pullback q T.hom := by
  have hb : a.inv ≫ pullback.snd p P.hom = pullback.snd q P.hom := by
    rw [← ha, a.inv_hom_id_assoc]
  exact ⟨restrictedHom p q f a.hom ha, restrictedHom q p f a.inv hb,
    restrictedHom_comp_id p q f a.hom a.inv ha hb a.hom_inv_id,
    restrictedHom_comp_id q p f a.inv a.hom hb ha a.inv_hom_id⟩

theorem restrictedIso_fst : (restrictedIso p q f a ha).hom ≫ pullback.fst q T.hom =
    restriction p f ≫ a.hom ≫ pullback.fst q P.hom :=
  restrictedHom_fst p q f a.hom ha

theorem restrictedIso_snd : (restrictedIso p q f a ha).hom ≫ pullback.snd q T.hom =
    pullback.snd p T.hom :=
  restrictedHom_snd p q f a.hom ha

variable {n : ℕ} (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)

@[reassoc]
theorem marks_restriction (i : Fin n) :
    cartesianMarks p T.hom s hs i ≫ restriction p f =
      f.left ≫ cartesianMarks p P.hom s hs i := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, restriction_fst, cartesianMarks_fst,
      cartesianMarks_fst, ← Category.assoc, Over.w]
  · rw [Category.assoc, Category.assoc, restriction_snd, cartesianMarks_snd_assoc,
      cartesianMarks_snd, Category.comp_id]

end WP.AlgebraicGeometry.MarkedCurves.MarkedParameter

namespace WP.AlgebraicGeometry.MarkedCurves.MarkedParameter

variable {S : Scheme.{0}} {g n : ℕ} (F G : StableMarkedCurveFamily S g n) {P T V : Over S}

local notation "p" => F.prestable.projection
local notation "q" => G.prestable.projection
local notation "H" => actualStableMarkedIsomorphismZariskiSheaf F G

private abbrev marks (F : StableMarkedCurveFamily S g n) (T : Over S) :=
  cartesianMarks F.prestable.projection T.hom F.prestable.marks F.prestable.section_eq

/-- The total map of a genuine marked arrow on a test scheme. -/
abbrev total (x : (H).obj.obj (op T)) : pullback p T.hom ⟶ pullback q T.hom :=
  (show cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom from x).iso.hom

/-- The actual total-space projection detects equality of marked arrows. -/
theorem ext {x y : (H).obj.obj (op T)}
    (h : total F G x ≫ pullback.fst q T.hom = total F G y ≫ pullback.fst q T.hom) :
    x = y := by
  let a : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom := x
  let b : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom := y
  change a = b
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  change total F G x = total F G y
  exact pullback.hom_ext h (a.hom_over.trans b.hom_over.symm)

variable (a : pullback F.prestable.projection P.hom ≅ pullback G.prestable.projection P.hom)
    (ha : a.hom ≫ pullback.snd G.prestable.projection P.hom =
      pullback.snd F.prestable.projection P.hom)

/-- First image of an ordered mark under an unmarked isomorphism over the parameter. -/
def image (i : Fin n) : P ⟶ Over.mk q :=
  Over.homMk (marks F P i ≫ a.hom ≫ pullback.fst q P.hom) (by
    change (marks F P i ≫ a.hom ≫ pullback.fst q P.hom) ≫ q = P.hom
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc a.hom, ha,
      ← Category.assoc, cartesianMarks_snd, Category.id_comp])

/-- The matching original target mark over the same parameter. -/
def target (P : Over S) (i : Fin n) : P ⟶ Over.mk q :=
  Over.homMk (P.hom ≫ G.prestable.marks i) (by
    change (P.hom ≫ G.prestable.marks i) ≫ q = P.hom
    rw [Category.assoc, G.prestable.section_eq, Category.comp_id])

/-- The identities of the marked parameter locus are equivalent to preserving every
mark on the actual pullbacks. One equality after projection to the target suffices. -/
theorem marks_iff (f : T ⟶ P) (w : pullback p T.hom ⟶ pullback q T.hom)
    (hw : w ≫ pullback.snd q T.hom = pullback.snd p T.hom)
    (he : w ≫ pullback.fst q T.hom = restriction p f ≫ a.hom ≫ pullback.fst q P.hom) :
    (∀ i, f ≫ image F G a ha i = f ≫ target G P i) ↔
      ∀ i, marks F T i ≫ w = marks G T i := by
  apply forall_congr'
  intro i
  have hl : (f ≫ image F G a ha i).left =
      (marks F T i ≫ w) ≫ pullback.fst q T.hom := by
    rw [Category.assoc, he, marks_restriction_assoc]
    rfl
  have hr : (f ≫ target G P i).left = marks G T i ≫ pullback.fst q T.hom := by
    change f.left ≫ P.hom ≫ G.prestable.marks i = _
    rw [← Category.assoc, Over.w, cartesianMarks_fst]
  constructor
  · intro h
    apply pullback.hom_ext
    · rw [← hl, ← hr, h]
    · rw [Category.assoc, hw, cartesianMarks_snd, cartesianMarks_snd]
  · intro h
    apply Over.OverMorphism.ext
    rw [hl, hr, h]

/-- The fixed unmarked arrow restricts to a genuine ordered marked arrow on the locus. -/
theorem exists_markedRestriction (f : T ⟶ P)
    (h : ∀ i, f ≫ image F G a ha i = f ≫ target G P i) :
    ∃ x : (H).obj.obj (op T), total F G x ≫ pullback.fst q T.hom =
      restriction p f ≫ a.hom ≫ pullback.fst q P.hom := by
  let b := restrictedIso p q f a ha
  have hs := restrictedIso_snd p q f a ha
  have hf := restrictedIso_fst p q f a ha
  let x : cartesianStableFamily F T.hom ⟶ cartesianStableFamily G T.hom :=
    ⟨b, hs, (marks_iff F G a ha f b.hom hs hf).mp h⟩
  exact ⟨x, hf⟩

/-- After every further base change the restricted marked arrow has the same original
projection formula, with the composite parameter point. -/
theorem restriction_on_tests (f : T ⟶ P) (k : V ⟶ T) (x : (H).obj.obj (op T))
    (hx : total F G x ≫ pullback.fst q T.hom =
      restriction p f ≫ a.hom ≫ pullback.fst q P.hom) :
    total F G ((H).obj.map k.op x) ≫ pullback.fst q V.hom =
      restriction p (k ≫ f) ≫ a.hom ≫ pullback.fst q P.hom := by
  have e : total F G ((H).obj.map k.op x) ≫ pullback.fst q V.hom =
      restriction p k ≫ total F G x ≫ pullback.fst q T.hom :=
    stableMarkedPullHomRestriction_fst F G T.hom T.hom x k.left V.hom V.hom (Over.w k) (Over.w k)
  exact e.trans ((congrArg (fun z => restriction p k ≫ z) hx).trans
    (restriction_comp_assoc p f k _))

end WP.AlgebraicGeometry.MarkedCurves.MarkedParameter
