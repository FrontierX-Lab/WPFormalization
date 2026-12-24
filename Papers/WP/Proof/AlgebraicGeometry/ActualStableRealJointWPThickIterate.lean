import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickIsolate

/-! Iterated contraction to a fixed trinion with a prescribed singleton fibre. -/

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


variable (A : Family 0 n) [IsAffine A.base] [IsReduced A.base]
    (x : Point A.base) (hx : x ≫ A.ground = 𝟙 _)
local notation "X" => cartesianStableFamily A.family x
local notation "m" => A.family.prestable.marks
local notation "f" => A.family.prestable.projection

variable (u : Point (cartesianStableFamily A.family x).prestable.curve)
    (hu : SmoothAt (cartesianStableFamily A.family x).prestable.projection (u o))
    (ha : ∀ j, u ≠ (cartesianStableFamily A.family x).prestable.marks j)

variable (hp : u ≫ (cartesianStableFamily A.family x).prestable.projection = 𝟙 _)

variable (C : StableMarkedCurveFamily k 0 3)

include hu ha hx hp
set_option maxHeartbeats 600000 in
-- A singleton fibre survives the further contractions, even after labels are forgotten.
theorem isolate_all (hn : 3 ≤ n) :
    ∃ (w : Fin 3 ↪ Fin n) (q : A.family.prestable.curve ⟶ C.prestable.curve),
      q ≫ C.prestable.projection = f ≫ A.ground ∧
      (∀ i, A.family.prestable.marks (w i) ≫ q = A.ground ≫ C.prestable.marks i) ∧
      (∀ z, u ≫ pullback.fst A.family.prestable.projection x ≫ q =
        z ≫ pullback.fst A.family.prestable.projection x ≫ q → u = z) ∧
      ∀ y : Point A.base, y ≫ A.ground = 𝟙 _ →
        Smooth (cartesianStableFamily A.family y).prestable.projection →
        IsIso (pullback.fst A.family.prestable.projection y ≫ q) := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨q,_,hq,hm,_⟩ := to_three C A.ground A.family
    have hi (y : Point A.base) (hy : y ≫ A.ground = 𝟙 _) :
        IsIso (pullback.fst A.family.prestable.projection y ≫ q) := by
      let _ : IsIso (y ≫ A.ground) := by rw [hy]; infer_instance
      exact ((IsPullback.of_hasPullback A.family.prestable.projection y).paste_horiz hq)
        |>.isIso_fst_of_isIso
    let _ := hi x hx
    refine ⟨Function.Embedding.refl _,q,hq.w,hm,?_,fun y hy _ => hi y hy⟩
    exact fun _ => (cancel_mono _).mp
  | succ n hn ih =>
    obtain ⟨F,w,c,hc,hm,hs,ha',hi,hf⟩ := isolate_step A (by omega) x hx u hu ha hp
    let A' : Family 0 n := ⟨A.base,A.noetherian,A.ground,F⟩
    have hp' : (u ≫ fibreMap x c hc) ≫ (cartesianStableFamily F x).prestable.projection =
        𝟙 _ := by
      change (u ≫ fibreMap x c hc) ≫ pullback.snd _ _ = _
      rw [Category.assoc,fibreMap_snd]
      exact hp
    obtain ⟨v,b,hb,hm',hi',hf'⟩ := ih A' x hx (u ≫ fibreMap x c hc) hs ha' hp'
    have ht (y : Point A.base) : pullback.fst A.family.prestable.projection y ≫ c ≫ b =
        fibreMap y c hc ≫ pullback.fst F.prestable.projection y ≫ b := by
      rw [← Category.assoc (fibreMap _ _ _),fibreMap_fst]
      rfl
    refine ⟨v.trans w,c ≫ b,?_,?_,?_,?_⟩
    · rw [Category.assoc,hb,← Category.assoc,hc]
    · intro i
      change A.family.prestable.marks (w (v i)) ≫ c ≫ b = _
      rw [← Category.assoc,hm]
      exact hm' _
    · intro z he
      apply hi
      apply hi'
      rw [Category.assoc,Category.assoc z,← ht]
      exact he
    intro y hy hs'
    rw [ht]
    let _ := hf y hs'
    let _ := hf' y hy (fibre_smooth c hc y hs')
    infer_instance

end Tail
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
