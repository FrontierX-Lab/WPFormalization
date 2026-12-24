import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickClear

/-! A trinion chart separating a moving smooth point from all four marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}



namespace Tail


open SepTree.Cutting
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
local notation "P" => Scheme.Modules.pullback



open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open Fibre
local notation "o" => IsLocalRing.closedPoint ℂ


variable (A : Family 0 4) [IsAffine A.base] [IsReduced A.base]
  (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)

local notation "h₃" => (of_decide_eq_true rfl : 2 < 2 * 0 + 3)

local notation "X" => cartesianStableFamily A.family x
local notation "D" σ:max => drop h₃ (permuted A σ)
local notation "H" σ:max => cartesianStableFamily (Drop.old (D σ)) x

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

variable (C : StableMarkedCurveFamily k 0 3)
local notation "m" => A.family.prestable.marks
local notation "f" => A.family.prestable.projection

include hu ha hx in
theorem separating_map :
    ∃ (w : Fin 3 ↪ Fin 4) (q : A.family.prestable.curve ⟶ C.prestable.curve),
      q ≫ C.prestable.projection = f ≫ A.ground ∧
      (∀ i, (m) (w i) ≫ q = A.ground ≫ C.prestable.marks i) ∧
      (∀ j, u ≫ pullback.fst (f) x ≫ q ≠ x ≫ (m) j ≫ q) ∧
      ∀ y : Point A.base, y ≫ A.ground = 𝟙 _ →
        Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (pullback.fst (f) y ≫ q) := by
  obtain ⟨σ,hσ⟩ := projected_clear A x hx u hu ha
  let B := projected A x σ hx
  let w := (Fin.succEmb 3).trans σ.toEmbedding
  obtain ⟨v,_,hp,hm,_⟩ := to_three C A.ground (D σ).old
  have hi (y : Point A.base) (hy : y ≫ A.ground = 𝟙 _) :
      IsIso (pullback.fst (D σ).old.prestable.projection y ≫ v) := by
    let _ : IsIso (y ≫ A.ground) := by rw [hy]; infer_instance
    exact ((IsPullback.of_hasPullback (D σ).old.prestable.projection y).paste_horiz hp)
      |>.isIso_fst_of_isIso
  have ht (y : Point A.base) : pullback.fst (f) y ≫ (D σ).c ≫ v =
      fibreMap y (D σ).c (D σ).over_base ≫
        pullback.fst (D σ).old.prestable.projection y ≫ v := by
    rw [← Category.assoc (fibreMap _ _ _),fibreMap_fst]
    rfl
  refine ⟨w,(D σ).c ≫ v,?_,?_,?_,?_⟩
  · rw [Category.assoc,hp.w,← Category.assoc,(D σ).over_base]
    rfl
  · intro i
    change (permuted A σ).family.prestable.marks i.succ ≫ (D σ).c ≫ v = _
    rw [← Category.assoc,(D σ).marks,hm]
  · intro j he
    apply hσ j
    have hb : (X).prestable.marks j ≫ pullback.fst (f) x = x ≫ (m) j :=
      cartesianMarks_fst _ _ _ A.family.prestable.section_eq j
    have hc : B.contract = fibreMap x (D σ).c (D σ).over_base := by
      change (_ ≫ 𝟙 _) = _
      exact Category.comp_id _
    have H' := hi x hx
    change u ≫ B.contract = (X).prestable.marks j ≫ B.contract
    rw [hc]
    apply (cancel_mono (pullback.fst (D σ).old.prestable.projection x ≫ v)).mp
    rw [Category.assoc,Category.assoc,← ht,← Category.assoc ((X).prestable.marks j),
      hb,Category.assoc]
    exact he
  intro y hy hs
  rw [ht]
  let _ := keep_iso (permuted A σ) h₃ (D σ) y hs
  let _ := hi y hy
  infer_instance

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
