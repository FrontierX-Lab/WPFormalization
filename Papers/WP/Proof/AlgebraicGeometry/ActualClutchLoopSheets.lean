import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopNatural
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingScalar

/-! The normalization charts identify all sheets of the ordered self-node locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open ComplexEtale ComplexEtale.Pieces
open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
    {Y : ι → Family g (n + 2)}
    {P : Pieces Y d} (u : Cutoff P)
    {i j : Index Y} {x y : Model d}

abbrev glued (P : Pieces Y d) (i : Index Y) (x : Model d) := pinch (P.curve i x)

abbrev Sheets (i : Index Y) (x : Model d) :=
  Σ y : u.support,
    {w : join (P.curve i x) ⟶ join (P.curve u.target y.val) //
      Pinch.ordered (glued P i x) (glued P u.target y.val) w}

def sheets (i : Index Y) (x : Model d) :
    P.Sheets i u.target x u.support ≃ Sheets u i x :=
  Equiv.sigmaCongrRight (fun _ => Pinch.ordered_equiv _ _)

def weight (i : Index Y) (x : Model d) : ℝ :=
  ∑ᶠ z : Sheets u i x, u.weight z.1.val

theorem weight_eq (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) :
    weight u i x = mass R u i x := by
  rw [weight,mass_sheets R u hx]
  exact (finsum_eq_of_bijective (sheets u i x) (Equiv.bijective _) (fun _ => rfl)).symm

theorem partition {N : ℕ} (U : FiniteCover P N) (R : P.Pairs)
    (hx : x ∈ (P i).coordinates.domain) :
    (∑ a, weight (U.normalized R a) i x) = 1 := by
  simp only [weight_eq _ R hx,U.partition R hx]

def joinedFrame (P : Pieces Y d) (i : Index Y) (x : Model d) (t : Fin n) :
    unit pt ≅ markedCotangent (join (P.curve i x)) t :=
  Separating.frame P i x t.succ.succ ≪≫ (Pinch.cotangent (P.curve i x) (glued P i x) t).symm

theorem scalar_eq (w : P.curve i x ⟶ P.curve j y) (t : Fin n) :
    Separating.scalar (Pinch.act (glued P i x) (glued P j y) w) t
      (joinedFrame P i x t) (joinedFrame P j y t) =
      scalarOf (P := P) w t.succ.succ := by
  rw [← Separating.scalar_frame]
  unfold Separating.scalar joinedFrame
  congr 3
  apply Iso.ext
  have he := congrArg Iso.hom (Pinch.natural (glued P i x) (glued P j y) w t)
  simp only [Iso.trans_hom] at he
  simp only [Iso.trans_hom,Iso.symm_hom,Iso.trans_inv,Iso.symm_inv,
    Category.assoc (obj := Scheme.Modules pt)]
  rw [← Category.assoc _ _ (Separating.frame P j y t.succ.succ).inv,he,
    Category.assoc,Iso.inv_hom_id_assoc]

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
