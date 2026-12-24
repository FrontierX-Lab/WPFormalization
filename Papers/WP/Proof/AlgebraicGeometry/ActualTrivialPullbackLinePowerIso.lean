import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralFramedLinePowerHomVanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionRingTotalIso

/-! A trivial pullback of an original line gives the unit for
every literal framed power on that same pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y : Scheme.{0}} {M : X.Modules} {ι : Type} (O : ι → X.Opens)
    (A : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i))) (f : Y ⟶ X)

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O A i j

set_option maxRecDepth 4100 in
set_option maxHeartbeats 4900000 in
-- Compare the pulled power with the unit power on the common refinement.
/-- The pullback of each actual framed power is trivial when the
underlying original pullback is trivial. Both covers use the same pulled sheaf. -/
def actualTrivialPullbackFramedLinePower_unitIso (hO : iSup O = ⊤)
    (E : (Scheme.Modules.pullback f).obj M ≅ unit Y) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (actualZariskiGluedLine O (fun i j => u O A i j ^ d)) ≅
      unit Y := by
  let V (i : ι) := f ⁻¹ᵁ O i
  let N := (Scheme.Modules.pullback f).obj M
  let B := actualRankOneFrame_pullback O A f (Iso.refl N) hO
  let W : Option ι → Y.Opens := fun i => i.elim ⊤ V
  let C : ∀ i, N.over (W i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W i))
    | some i => B i
    | none => (SheafOfModules.overFunctor Y.ringCatSheaf (⊤ : Y.Opens)).mapIso E
  let w (i j : Option ι) : Γ(Y, W i ⊓ W j) := actualOpenFrameTransition W C i j ^ d
  have hDiag (i : Option ι) :
      openCoefficientRestriction (show W i ≤ W i ⊓ W i from le_inf le_rfl le_rfl) (w i i) = 1 := by
    change openCoefficientRestriction _ ((actualOpenFrameTransition W C i i).val ^ d) = 1
    rw [map_pow, actualOpenFrameTransition_diagonal W C, one_pow]
  have hCocycle (i j k : Option ι) :
      let S := W i ⊓ (W j ⊓ W k)
      openCoefficientRestriction (show S ≤ W i ⊓ W j from
        le_inf inf_le_left (inf_le_right.trans inf_le_left)) (w i j) *
        openCoefficientRestriction (show S ≤ W j ⊓ W k from inf_le_right) (w j k) =
      openCoefficientRestriction (show S ≤ W i ⊓ W k from
        le_inf inf_le_left (inf_le_right.trans inf_le_right)) (w i k) := by
    dsimp only
    change openCoefficientRestriction _ ((actualOpenFrameTransition W C i j).val ^ d) *
      openCoefficientRestriction _ ((actualOpenFrameTransition W C j k).val ^ d) =
        openCoefficientRestriction _ ((actualOpenFrameTransition W C i k).val ^ d)
    rw [map_pow, map_pow, map_pow, ← mul_pow,
      actualOpenFrameTransition_cocycle W C i j k inf_le_left
        (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)]
  have hV : iSup V = ⊤ := f.iSup_preimage_eq_top hO
  let r (_ : Unit) : Option ι := none
  have hT : iSup (fun t => W (r t)) = ⊤ := iSup_const
  let eV := actualZariskiGluedLine_subcoverIso W w hDiag hCocycle some hV
  let eT := actualZariskiGluedLine_subcoverIso W w hDiag hCocycle r hT
  let P := actualZariskiGluedLine (fun t => W (r t)) (fun i j => w (r i) (r j))
  let frame := actualZariskiGluedLine_overFrame (fun t => W (r t))
    (fun i j => w (r i) (r j)) (fun i => hDiag (r i))
    (fun i j k => hCocycle (r i) (r j) (r k)) ()
  let z := Y.topIso
  let b : (Scheme.Modules.pullback z.hom).obj P ≅ unit (⊤ : Y.Opens).toScheme :=
    actualOpenFrame_pullbackIso frame
  let trivial : P ≅ unit Y := ((Scheme.Modules.pullbackId Y).app P).symm ≪≫
    ((Scheme.Modules.pullbackCongr z.inv_hom_id).app P).symm ≪≫
    ((Scheme.Modules.pullbackComp z.inv z.hom).app P).symm ≪≫
    (Scheme.Modules.pullback z.inv).mapIso b ≪≫ unitPullbackIso z.inv
  have hW : (fun i j => w (some i) (some j)) =
      (fun i j => actualZariskiGluedLine_restrictTransition O (u O A) f i j ^ d) := by
    have h := actualRankOneFrame_pullback_transition O A f (Iso.refl N) hO
    exact congrArg (fun a (i j : ι) => a i j ^ d) h
  exact actualZariskiLinePower_pullbackIso O A f hO d ≪≫
    (eqToIso (congrArg (actualZariskiGluedLine V) hW)).symm ≪≫ eV.symm ≪≫ eT ≪≫ trivial

end WP.AlgebraicGeometry.MarkedCurves
