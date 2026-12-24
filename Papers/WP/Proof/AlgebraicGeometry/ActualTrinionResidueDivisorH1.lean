import Papers.WP.Proof.AlgebraicGeometry.ActualGenusZeroTrinionMarkedFamily
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleMarkDivisorMarkedIso
import Papers.WP.Proof.AlgebraicGeometry.ActualSheafCohomologyHomeomorphism
import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeInfinityNativeH1
import Papers.WP.Proof.Geometry.RelativeProjectiveLineStandardMark

/-! Vanishing of the original positive single-mark Cartier line on every
actual field fibre of the original rational stable trinion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.ComponentStability WP.Geometry.RelativeP1
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveLineSpecialPoints
open scoped WP.Geometry.RelativeP1

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The positive Cartier line of the original third mark on every actual
field fibre has zero native sheaf H¹. -/
theorem actualGenusZeroTrinionFibre_positiveDivisor_H1_zero
    {S : Scheme.{0}} (F : PointedRationalStableFamily S 3)
    (K : Type) [Field K] (y : Spec (CommRingCat.of K) ⟶ S) :
    let A := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
    let X := A.prestable.curve
    let := structureHasExt X
    Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj
      (actualSingleMarkDivisorLine A 2)).H 1) := by
  let A := cartesianStableFamily (actualGenusZeroTrinionStableMarkedFamily F) y
  let X := A.prestable.curve
  let M := actualSingleMarkDivisorLine A 2
  let := structureHasExt X
  let ρ : Polynomial K →+* K := Polynomial.evalRingHom 0
  let L := Line K K ρ
  let a := (actualGenusZeroTrinionFibre_markedIso_unique F K y).default
  have hbase : basePoint K K ρ = 𝟙 _ := by
    rw [basePoint, ← Spec.map_id]
    congr 1
    ext r
    exact Polynomial.eval_C
  have hi : IsIso (toLine K K ρ) := by
    have : IsIso (basePoint K K ρ) := hbase ▸ inferInstanceAs (IsIso (𝟙 _))
    change IsIso (pullback.fst (lineStructureMorphism K) (basePoint K K ρ))
    infer_instance
  let r := asIso (toLine K K ρ)
  let f : L ≅ X := r ≪≫ a.iso.symm
  let τ := chartMark K K ρ true 0
  let σ := A.prestable.marks 2
  have hτ : τ ≫ r.hom = specialPoint K 2 := by
    have ht : originalRelativeMark K (basePoint K K ρ) 2 = τ :=
      originalRelativeMark_charts K K ρ 2
    change τ ≫ toLine K K ρ = _
    rw [← ht]
    simp [originalRelativeMark, toLine, hbase]
  have hm : τ ≫ f.hom = σ := by
    have hh := hτ.trans (a.marks 2).symm
    change τ ≫ (r.hom ≫ a.iso.inv) = fibreMarks F.prestable y 2
    calc
      _ = (τ ≫ r.hom) ≫ a.iso.inv := (Category.assoc _ _ _).symm
      _ = (fibreMarks F.prestable y 2 ≫ a.iso.hom) ≫ a.iso.inv := congrArg (· ≫ a.iso.inv) hh
      _ = _ := by simp
  let N := homSheaf L (ideal τ) (unit L)
  let : IsIso (Pullback.comparison f.hom (ideal σ) (unit X)) :=
    actualSingleMarkDivisorLine_homComparison_isIso_over_any_base A 2 f.hom
  let b : (Scheme.Modules.pullback f.hom).obj M ≅ N :=
    asIso (Pullback.comparison f.hom (ideal σ) (unit X)) ≪≫
      Pullback.homIso L (actualSectionIdeal_pullbackIso_of_iso τ σ f hm)
        (WP.Geometry.GlobalConormal.unitPullbackIso f.hom)
  let E := actualModulePushforwardEquiv f
  let c := (Scheme.Modules.pullbackPushforwardAdjunction f.hom).leftAdjointUniq E.symm.toAdjunction
  let w : M ≅ (Scheme.Modules.pushforward f.hom).obj N :=
    (E.counitIso.app M).symm ≪≫ E.functor.mapIso ((c.app M).symm ≪≫ b)
  let e := Scheme.forgetToTop.mapIso f
  let := structureHasExt L
  let N₀ := originalInfinityPositiveAdditiveSheaf K K ρ
  let N₁ := (TopCat.Sheaf.pushforward AddCommGrpCat e.hom).obj N₀
  have hN₀ : Subsingleton (N₀.H 1) := originalInfinityPositive_native_H1_subsingleton K K ρ
  let u := nativeSheafCohomology_pushforward_equiv e N₀ 1
  have hN₁ : Subsingleton (N₁.H 1) := ⟨fun x y => u.symm.injective (hN₀.elim _ _)⟩
  let j : (SheafOfModules.toSheaf X.ringCatSheaf).obj M ≅ N₁ :=
    (SheafOfModules.toSheaf X.ringCatSheaf).mapIso w
  have hl : Function.LeftInverse (Sheaf.H.map j.inv 1) (Sheaf.H.map j.hom 1) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, j.hom_inv_id, Sheaf.H.map_id_apply]
  exact ⟨fun x y => hl.injective (hN₁.elim _ _)⟩

end WP.AlgebraicGeometry.MarkedCurves
