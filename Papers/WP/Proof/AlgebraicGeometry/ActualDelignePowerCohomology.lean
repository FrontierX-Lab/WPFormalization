import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePowerInFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1

/-! Changing the frames of an actual power in the native vanishing theorem. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite TopologicalSpace
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M N : X.Modules} {ι : Type} (O : ι → X.Opens)

variable (F : Frames M O) (G : Frames N O) (a : M ⟶ N)

local notation "res" => openCoefficientRestriction

private theorem powerDiagonal (d : ℕ) (i : ι) :
    res (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (change O F i i ^ d) = 1 := by
  rw [map_pow, actualOpenFrameTransition_diagonal O F i, one_pow]

private theorem powerCocycle (d : ℕ) (i j k : ι) :
    let T := O i ⊓ (O j ⊓ O k)
    res (show T ≤ O i ⊓ O j from le_inf inf_le_left
      (inf_le_right.trans inf_le_left)) (change O F i j ^ d) *
      res (show T ≤ O j ⊓ O k from inf_le_right) (change O F j k ^ d) =
      res (show T ≤ O i ⊓ O k from le_inf inf_le_left
        (inf_le_right.trans inf_le_right)) (change O F i k ^ d) := by
  let T := O i ⊓ (O j ⊓ O k)
  let hi : T ≤ O i := inf_le_left
  let hj : T ≤ O j := inf_le_right.trans inf_le_left
  let hk : T ≤ O k := inf_le_right.trans inf_le_right
  change res (le_inf hi hj) (change O F i j ^ d) * res (le_inf hj hk) (change O F j k ^ d) =
    res (le_inf hi hk) (change O F i k ^ d)
  rw [map_pow, map_pow, map_pow, ← mul_pow, actualOpenFrameTransition_cocycle O F i j k hi hj hk]


variable {κ : Type} (P : κ → X.Opens) (H : Frames M P)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)

private def both : Frames M (Sum.elim O P)
  | .inl i => F i
  | .inr j => H j

def reframe (d : ℕ) : powers O F d ≅ powers P H d :=
  let T := Sum.elim O P
  let I := both O F P H
  let e {μ : Type} := actualZariskiGluedLine_subcoverIso (κ := μ) T (fun i j => change T I i j ^ d)
    (powerDiagonal T I d) (powerCocycle T I d)
  (e Sum.inl hO).symm ≪≫ e Sum.inr hP

open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

abbrev Vanish (d : ℕ) : Prop :=
  letI := structureHasExt X
  Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (powers O F d)).H 1)

include hO hP p in
theorem vanishing_reframe (d : ℕ)
    (hz : Subsingleton (actualNativeAffineModuleCohomology p (powers O F d) 1)) :
    Vanish P H d := by
  let := structureHasExt X
  let j := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso (reframe O F P H hO hP d).symm
  have hj : Function.LeftInverse (Sheaf.H.map j.inv 1) (Sheaf.H.map j.hom 1) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, j.hom_inv_id, Sheaf.H.map_id_apply]
  exact ⟨fun _ _ => hj.injective (hz.elim _ _)⟩

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
