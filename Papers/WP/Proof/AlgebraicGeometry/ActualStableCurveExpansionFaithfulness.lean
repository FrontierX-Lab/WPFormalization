import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedReducedDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRecoverSection

/-! Faithfulness of the contraction on arrows out of an expanded section over a reduced base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

section Rigidity

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] [IsReduced S]
    {g : ℕ} (F : StableMarkedCurveFamily S g 0) (s : S ⟶ F.prestable.curve)

private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev u := actualUniversalExpansionToOriginal F s

/-- The original expansion detects its marked automorphisms over any reduced base. -/
theorem actualUniversalExpansion_rigid (a : A F s ⟶ A F s)
    (ha : a.iso.hom ≫ u F s = u F s) : a = 𝟙 _ := by
  apply actualStableMarked_eq_id_of_geometricFibres a
  intro K _ _ y
  apply actualUniversalExpansion_field_rigid F s y
  let P := (A F s).prestable
  have he : ((cartesianStableFamilyFunctor y).map a).iso.hom ≫ pullback.fst P.projection y =
      pullback.fst P.projection y ≫ a.iso.hom :=
    a.cartesian_hom_fst y P.section_eq P.section_eq
  rw [← Category.assoc, he, Category.assoc]
  exact congrArg (fun f => pullback.fst P.projection y ≫ f) ha

end Rigidity

namespace StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g : ℕ) := StableMarkedFamilyOver U g 1

variable {g : ℕ} (h : 2 < 2 * g) {X Y : M g}

private theorem injective_of_vertical
    (H : ∀ a : X ⟶ X, a.baseMap = 𝟙 _ → (retainPoint h).map a = 𝟙 _ → a = 𝟙 _) :
    Function.Injective (fun a : X ⟶ Y => (retainPoint h).map a) := by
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
  rw [H k hk he, Category.id_comp] at hk'
  exact hk'.symm

variable (W : StableCurveWithSection U g) [W.family.base.IsSeparated] [IsReduced W.family.base]

set_option maxRecDepth 5500 in
set_option maxHeartbeats 4000000 in
-- The relative isomorphism is the top edge of the same Cartesian square.
/-- For a reduced base, contraction is faithful on arbitrary Cartesian arrows
out of an actual expansion. The target need not itself be an expansion. -/
theorem retainPoint_injective_from_expansion :
    Function.Injective (fun a : W.expandSection ⟶ Y => (retainPoint h).map a) := by
  apply injective_of_vertical h
  intro a ha he
  let Z := W.expandSection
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
  have hu : b.iso.hom ≫ actualUniversalExpansionToOriginal W.family.family W.point =
      actualUniversalExpansionToOriginal W.family.family W.point := by
    have hu : (forgetContraction h).app Z ≫ (W.recoverSection h).hom.val.totalMap =
        actualUniversalExpansionToOriginal W.family.family W.point := W.recoverSection_contraction h
    rw [← hu, ← Category.assoc]
    exact congrArg (fun f => f ≫ (W.recoverSection h).hom.val.totalMap) hf
  have hb := actualUniversalExpansion_rigid W.family.family W.point b hu
  exact Arrow.ext ha (congrArg (fun f : Z.family ⟶ Z.family => f.iso.hom) hb)

end StableMarkedFamilyOver

end WP.AlgebraicGeometry.MarkedCurves
