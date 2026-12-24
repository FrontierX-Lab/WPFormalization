import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionPulledRigidity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableCurveRecoverSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFamilyOverPullback

/-! Equality of Cartesian arrows into an expanded family is detected by
the retained point functor, including with a nonseparated source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev W (g : ℕ) := StableCurveWithSection U g
private abbrev M (g : ℕ) := StableMarkedFamilyOver U g 1

variable {g : ℕ} (h : 2 < 2 * g)
    (Y : W g) [Y.family.base.IsSeparated] {X : M g}

/-- Two maps into an expansion with the same underlying map on the bases
and the same composite with the original contraction are equal. -/
theorem expansion_target_ext (a b : X ⟶ Y.expandSection) (hb : a.baseMap = b.baseMap)
    (hc : a.totalMap ≫ actualUniversalExpansionToOriginal Y.family.family Y.point =
      b.totalMap ≫ actualUniversalExpansionToOriginal Y.family.family Y.point) : a = b := by
  let e := arrowEquiv Y.expandSection X a.baseMap a.ground_eq
  let A := e ⟨a, rfl⟩
  let B := e ⟨b, hb.symm⟩
  let r := pullback.fst Y.expandSection.family.prestable.projection a.baseMap
  have ha : A.iso.hom ≫ r = a.totalMap :=
    arrowEquiv_total Y.expandSection X a.baseMap a.ground_eq ⟨a, rfl⟩
  have hb' : B.iso.hom ≫ r = b.totalMap :=
    arrowEquiv_total Y.expandSection X a.baseMap a.ground_eq ⟨b, hb.symm⟩
  have he : A = B := by
    apply actualUniversalExpansion_pulled_eq_of_contraction Y.family.family Y.point
      Y.section_eq a.baseMap
    change A.iso.hom ≫ r ≫ _ = B.iso.hom ≫ r ≫ _
    rw [← Category.assoc, ha, ← Category.assoc, hb', hc]
  exact congrArg Subtype.val (e.injective he)

/-- Contraction is injective on Cartesian arrows into an expanded family.
In particular the arrows may originate over an arbitrary locally Noetherian test. -/
theorem retainPoint_injective_into_expansion :
    Function.Injective (fun a : X ⟶ Y.expandSection => (retainPoint h).map a) := by
  intro a b hab
  apply expansion_target_ext Y a b (congrArg (fun u => u.val.baseMap) hab)
  have he : a.totalMap ≫ (forgetContraction h).app Y.expandSection =
      b.totalMap ≫ (forgetContraction h).app Y.expandSection := by
    have hf : ((retainPoint h).map a).val.totalMap = ((retainPoint h).map b).val.totalMap :=
      congrArg (fun u => u.val.totalMap) hab
    exact ((forgetContraction h).naturality a).trans
      ((congrArg ((forgetContraction h).app X ≫ ·) hf).trans
        ((forgetContraction h).naturality b).symm)
  have hr : (forgetContraction h).app Y.expandSection ≫ (Y.recoverSection h).hom.val.totalMap =
      actualUniversalExpansionToOriginal Y.family.family Y.point := Y.recoverSection_contraction h
  rw [← hr, ← Category.assoc, ← Category.assoc, he]

/-- Uniqueness also holds into arbitrary pullbacks and all objects equipped
with a Cartesian map to an expansion. -/
theorem retainPoint_injective_into_expansion_pullback {Z : M g} (k : Z ⟶ Y.expandSection) :
    Function.Injective (fun a : X ⟶ Z => (retainPoint h).map a) := by
  intro a b e
  have hb : a.baseMap = b.baseMap := congrArg (fun u => u.val.baseMap) e
  have he : a ≫ k = b ≫ k := by
    apply retainPoint_injective_into_expansion h Y
    exact ((retainPoint h).map_comp a k).trans
      ((congrArg (· ≫ (retainPoint h).map k) e).trans ((retainPoint h).map_comp b k).symm)
  obtain ⟨_, _, unique⟩ := lift_unique (b ≫ k) k b.baseMap rfl
  exact (unique a ⟨hb, he⟩).trans (unique b ⟨rfl, rfl⟩).symm

end WP.AlgebraicGeometry.MarkedCurves.StableMarkedFamilyOver
