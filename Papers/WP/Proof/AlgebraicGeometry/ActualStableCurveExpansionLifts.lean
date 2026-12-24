import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRecoverSection
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionKernelRigidity

/-! Uniqueness and composition of Cartesian lifts between expansions, including
nonreduced families. The only remaining lifting question is existence. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev W (g : ℕ) := StableCurveWithSection U g
private abbrev M (g : ℕ) := StableMarkedFamilyOver U g 1

variable {g : ℕ} (h : 2 < 2 * g)

namespace StableMarkedFamilyOver

variable (X : W g) [X.family.base.IsSeparated]

private theorem expansion_vertical_id (a : X.expandSection ⟶ X.expandSection)
    (ha : a.baseMap = 𝟙 _) (he : (retainPoint h).map a = 𝟙 _) : a = 𝟙 _ := by
  let Z := X.expandSection
  let _ : IsIso a.baseMap := by rw [ha]; infer_instance
  let _ : IsIso a.totalMap := a.square.isIso_fst_of_isIso inferInstance
  let b : Z.family ⟶ Z.family := {
    iso := asIso a.totalMap
    hom_over := a.square.w.trans (by rw [ha, Category.comp_id])
    marks i := (a.marks i).trans (by rw [ha, Category.id_comp]) }
  have hf : a.totalMap ≫ (forgetContraction h).app Z = (forgetContraction h).app Z := by
    have ht : ((retainPoint h).map a).val.totalMap = 𝟙 _ :=
      congrArg (fun v => v.val.totalMap) he
    exact ((forgetContraction h).naturality a).trans
      ((congrArg (fun f => (forgetContraction h).app Z ≫ f) ht).trans (Category.comp_id _))
  have hu : b.iso.hom ≫ actualUniversalExpansionToOriginal X.family.family X.point =
      actualUniversalExpansionToOriginal X.family.family X.point := by
    have ht : (forgetContraction h).app Z ≫ (X.recoverSection h).hom.val.totalMap =
        actualUniversalExpansionToOriginal X.family.family X.point := X.recoverSection_contraction h
    rw [← ht, ← Category.assoc]
    exact congrArg (fun f => f ≫ (X.recoverSection h).hom.val.totalMap) hf
  have hb := actualUniversalExpansion_kernel_rigid X.family.family X.point X.section_eq b hu
  exact Arrow.ext ha (congrArg (fun f : Z.family ⟶ Z.family => f.iso.hom) hb)

/-- Retaining the contracted point detects all Cartesian arrows out of an
expansion over a separated locally Noetherian base. The target is arbitrary. -/
theorem retainPoint_injective_of_expansion {Y : M g} :
    Function.Injective (fun a : X.expandSection ⟶ Y => (retainPoint h).map a) := by
  intro a b hab
  have hb : a.baseMap = b.baseMap := congrArg (fun v => v.val.baseMap) hab
  obtain ⟨k, ⟨hk, hk'⟩, _⟩ := lift_unique a b (𝟙 _) ((Category.id_comp _).trans hb.symm)
  have he : (retainPoint h).map k = 𝟙 _ := by
    let v := (retainPoint h).map b
    have hcomp : (retainPoint h).map k ≫ v = v :=
      ((retainPoint h).map_comp k b).symm.trans
        ((congrArg (retainPoint h).map hk').trans hab)
    obtain ⟨_, _, uniq⟩ := StableCurveWithSection.lift_unique v v (𝟙 _) (Category.id_comp _)
    exact (uniq _ ⟨hk, hcomp⟩).trans (uniq (𝟙 _) ⟨rfl, Category.id_comp _⟩).symm
  rw [expansion_vertical_id h X k hk he, Category.id_comp] at hk'
  exact hk'.symm

end StableMarkedFamilyOver

namespace StableCurveWithSection

open StableMarkedFamilyOver

variable {X Y Z : W g} [X.family.base.IsSeparated] [Y.family.base.IsSeparated]
    [Z.family.base.IsSeparated]

private abbrev u (X : W g) [X.family.base.IsSeparated] :=
  actualUniversalExpansionToOriginal X.family.family X.point

/-- The arrow between the input families actually induced by a Cartesian
arrow between their expanded stable pointed curves. -/
def recoveredMap (a : X.expandSection ⟶ Y.expandSection) : X ⟶ Y :=
  (X.recoverSection h).inv ≫ (retainPoint h).map a ≫ (Y.recoverSection h).hom

theorem recoveredMap_injective :
    Function.Injective (recoveredMap (X := X) (Y := Y) h) := by
  intro a b he
  apply retainPoint_injective_of_expansion h X
  exact (cancel_epi (X.recoverSection h).inv).mp he |>
    (cancel_mono (Y.recoverSection h).hom).mp

theorem recoveredMap_id (X : W g) [X.family.base.IsSeparated] :
    recoveredMap h (𝟙 X.expandSection) = 𝟙 X := by
  rw [recoveredMap, (retainPoint h).map_id, Category.id_comp, Iso.inv_hom_id]

theorem recoveredMap_comp (a : X.expandSection ⟶ Y.expandSection)
    (b : Y.expandSection ⟶ Z.expandSection) :
    recoveredMap h (a ≫ b) = recoveredMap h a ≫ recoveredMap h b := by
  simp only [recoveredMap, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

theorem recoveredMap_base (a : X.expandSection ⟶ Y.expandSection) :
    (recoveredMap h a).val.baseMap = a.baseMap := by
  change 𝟙 X.expandSection.base ≫ a.baseMap ≫ 𝟙 Y.expandSection.base = _
  rw [Category.id_comp, Category.comp_id]

/-- Naturality of recovery on the actual total spaces. -/
theorem recoveredMap_contraction (a : X.expandSection ⟶ Y.expandSection) :
    a.totalMap ≫ u Y = u X ≫ (recoveredMap h a).val.totalMap := by
  have he : (X.recoverSection h).hom ≫ recoveredMap h a =
      (retainPoint h).map a ≫ (Y.recoverSection h).hom := by
    rw [recoveredMap, Iso.hom_inv_id_assoc]
  have ht : (X.recoverSection h).hom.val.totalMap ≫ (recoveredMap h a).val.totalMap =
      ((retainPoint h).map a).val.totalMap ≫ (Y.recoverSection h).hom.val.totalMap :=
    congrArg (fun f => f.val.totalMap) he
  have hn : a.totalMap ≫ (forgetContraction h).app Y.expandSection =
      (forgetContraction h).app X.expandSection ≫ ((retainPoint h).map a).val.totalMap :=
    (forgetContraction h).naturality a
  have e (T : W g) [T.family.base.IsSeparated] : (forgetContraction h).app T.expandSection ≫
      (T.recoverSection h).hom.val.totalMap = u T := T.recoverSection_contraction h
  rw [← e X, ← e Y, Category.assoc,
    ht, ← Category.assoc, hn, Category.assoc]

/-- Lifting an arrow between the original objects is equivalent to lifting
its base map and its contraction square. -/
theorem recoveredMap_eq_iff (a : X.expandSection ⟶ Y.expandSection) (b : X ⟶ Y) :
    recoveredMap h a = b ↔ a.baseMap = b.val.baseMap ∧ a.totalMap ≫ u Y = u X ≫ b.val.totalMap := by
  constructor
  · rintro rfl
    exact ⟨(recoveredMap_base h a).symm, recoveredMap_contraction h a⟩
  · rintro ⟨hb, hc⟩
    refine Subtype.ext (Arrow.ext ((recoveredMap_base h a).trans hb) ?_)
    have he := (recoveredMap_contraction h a).symm.trans hc
    exact (actualUniversalExpansionToOriginal_existsUnique_desc X.family.family X.point
      X.section_eq (u X ≫ b.val.totalMap) (fun _ _ hx => congrArg b.val.totalMap hx)).unique he rfl

end StableCurveWithSection

end WP.AlgebraicGeometry.MarkedCurves
