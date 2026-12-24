import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingBranchLine
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingSheets
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedMetricEquivariance

/-! Comparison scalars in frames of the glued curve are inherited from its components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open ComplexEtale ComplexEtale.Pieces

local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g h m n d e : ℕ} {ι κ : Type}
    {Y : ι → Family g (m + 1)} {Z : κ → Family h (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e}
    (u : Cutoff P) (v : Cutoff Q)
    {i : Index Y} {j : Index Z} {x : Model d} {y : Model e}

open WP.Geometry.IntrinsicConormalMatching.Coherence

def frame (P : Pieces Y d) (i : Index Y) (x : Model d) (t : Fin (m + 1)) :
    unit pt ≅ markedCotangent (P.curve i x) t :=
  inducedFrame (P.family i).family ((P i).coordinates.point x) t ((P i).frames t)

def scalar {A B : StableMarkedCurveFamily pt g n} (w : A ⟶ B)
    (t : Fin n) (r : unit pt ≅ markedCotangent A t) (s : unit pt ≅ markedCotangent B t) : ℂ :=
  complexPointEval (𝟙 pt)
    (unitIsoCoefficient ((r ≪≫ stableMarkedCotangent_iso w t) ≪≫ s.symm)).val

theorem scalar_frame {a : Index Y} {p : Model d} (w : P.curve i x ⟶ P.curve a p)
    (t : Fin (m + 1)) :
    scalar w t (frame P i x t) (frame P a p t) = scalarOf (P := P) w t := by
  rw [scalarOf,transition_induced]
  rfl

variable {a : Index Y} {b : Index Z} {p : Model d} {q : Model e}

def leftFrame (P : Pieces Y d) (Q : Pieces Z e)
    (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) (t : Fin m) :
    unit pt ≅ markedCotangent (glued P Q i j x y).family (t.castAdd n) :=
  frame P i x t.castSucc ≪≫ ((glued P Q i j x y).leftIso t).symm

theorem left_scalar (u : P.curve i x ⟶ P.curve a p) (v : Q.curve j y ⟶ Q.curve b q)
    (t : Fin m) :
    scalar (branch (glued P Q i j x y) (glued P Q a b p q) u v) (t.castAdd n)
      (leftFrame P Q i j x y t) (leftFrame P Q a b p q t) =
      scalarOf (P := P) u t.castSucc := by
  rw [← scalar_frame]
  unfold scalar leftFrame
  congr 3
  apply Iso.ext
  have he := congrArg Iso.hom
    (left_branch (glued P Q i j x y) (glued P Q a b p q) u v t)
  simp only [Iso.trans_hom] at he
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Iso.symm_inv,
    Category.assoc (obj := Scheme.Modules pt)]
  rw [← Category.assoc _ _ (frame P a p t.castSucc).inv,he,
    Category.assoc,Iso.inv_hom_id_assoc]

def rightFrame (P : Pieces Y d) (Q : Pieces Z e)
    (i : Index Y) (j : Index Z) (x : Model d) (y : Model e) (t : Fin n) :
    unit pt ≅ markedCotangent (glued P Q i j x y).family (t.natAdd m) :=
  frame Q j y t.castSucc ≪≫ ((glued P Q i j x y).rightIso t).symm

theorem right_scalar (u : P.curve i x ⟶ P.curve a p) (v : Q.curve j y ⟶ Q.curve b q)
    (t : Fin n) :
    scalar (branch (glued P Q i j x y) (glued P Q a b p q) u v) (t.natAdd m)
      (rightFrame P Q i j x y t) (rightFrame P Q a b p q t) =
      scalarOf (P := Q) v t.castSucc := by
  rw [← scalar_frame]
  unfold scalar rightFrame
  congr 3
  apply Iso.ext
  have he := congrArg Iso.hom
    (right_branch (glued P Q i j x y) (glued P Q a b p q) u v t)
  simp only [Iso.trans_hom] at he
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Iso.symm_inv,
    Category.assoc (obj := Scheme.Modules pt)]
  rw [← Category.assoc _ _ (frame Q b q t.castSucc).inv,he,
    Category.assoc,Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
