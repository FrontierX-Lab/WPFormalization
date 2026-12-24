import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopOrdered
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchNatural

/-! Compute the two ordered branches directly from the action on the nodal conormal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

namespace Pinch
variable {g n : ℕ} {C D : StableMarkedCurveFamily (pt K) g (n + 2)}
    [IsAlgClosed K] (P : Pair C) (Q : Pair D)

abbrev Oriented := {v : Arrows P Q // ordered P Q v}

theorem ordered_inv_base (v : Oriented P Q) :
    Q.base ≫ v.val.iso.inv = P.base := by
  obtain ⟨u,h⟩ := act_onto P Q v.val v.property
  rw [← h]
  exact induced_base Q P u.symm

def carry (v : Oriented P Q) : conormal P.base ⟶ conormal Q.base :=
  along P.base Q.base v.val.iso.inv (ordered_inv_base P Q v)

def blocks (v : Oriented P Q) :
    markedCotangent C 0 ⊞ markedCotangent C 1 ⟶ markedCotangent D 0 ⊞ markedCotangent D 1 :=
  (originCotangent C P).inv ≫ carry P Q v ≫ (originCotangent D Q).hom

theorem blocks_act (u : C ⟶ D) :
    blocks P Q (ordered_equiv P Q u) =
      biprod.map (stableMarkedCotangent_iso u 0).hom (stableMarkedCotangent_iso u 1).hom := by
  change (originCotangent C P).inv ≫ nodePull Q P u.symm ≫ (originCotangent D Q).hom = _
  rw [node_pull,Iso.inv_hom_id_assoc]
  rfl

def slot (n : ℕ) (s : Bool) : Fin (n + 2) := if s then 1 else 0

def diagonal (v : Oriented P Q) (s : Bool) :
    markedCotangent C (slot n s) ⟶ markedCotangent D (slot n s) :=
  match s with
  | false => biprod.inl ≫ blocks P Q v ≫ biprod.fst
  | true => biprod.inr ≫ blocks P Q v ≫ biprod.snd

omit [IsAlgClosed K] in
private theorem left_map {X Y X' Y' : (k).Modules} (a : X ⟶ X') (b : Y ⟶ Y') :
    biprod.inl ≫ biprod.map a b ≫ biprod.fst = a := by
  rw [biprod.map_fst,biprod.inl_fst_assoc]

omit [IsAlgClosed K] in
private theorem right_map {X Y X' Y' : (k).Modules} (a : X ⟶ X') (b : Y ⟶ Y') :
    biprod.inr ≫ biprod.map a b ≫ biprod.snd = b := by
  rw [biprod.map_snd,biprod.inr_snd_assoc]

theorem diagonal_act (u : C ⟶ D) (s : Bool) :
    diagonal P Q (ordered_equiv P Q u) s = (stableMarkedCotangent_iso u (slot n s)).hom := by
  cases s <;> simp only [diagonal,blocks_act]
  · exact left_map (stableMarkedCotangent_iso u 0).hom (stableMarkedCotangent_iso u 1).hom
  exact right_map (stableMarkedCotangent_iso u 0).hom (stableMarkedCotangent_iso u 1).hom

def branchIso (v : Oriented P Q) (s : Bool) :
    markedCotangent C (slot n s) ≅ markedCotangent D (slot n s) := by
  have e : IsIso (diagonal P Q v s) := by
    obtain ⟨u,rfl⟩ := (ordered_equiv P Q).surjective v
    rw [diagonal_act]
    infer_instance
  exact asIso (diagonal P Q v s)

theorem branchIso_act (u : C ⟶ D) (s : Bool) :
    branchIso P Q (ordered_equiv P Q u) s = stableMarkedCotangent_iso u (slot n s) :=
  Iso.ext (diagonal_act P Q u s)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
