import Papers.WP.Proof.AlgebraicGeometry.ActualClutchSeparatingArrow

/-! The marked frame units of the full clutching arrow are those of the factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating

open Contract
variable {S T U : Scheme.{0}} {g h m n : ℕ}
    {A : StableMarkedCurveFamily S g (m + 1)} {B : StableMarkedCurveFamily S h (n + 1)}
    {C : StableMarkedCurveFamily T g (m + 1)} {D : StableMarkedCurveFamily T h (n + 1)}

open ComplexEtale WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.SectionConormal.BaseChange

variable {E : StableMarkedCurveFamily U g (m + 1)} {F : StableMarkedCurveFamily U h (n + 1)}
    (K : Join C D) (L : Join E F) {f : S ⟶ T} {q : S ⟶ U}
    [IsAffine S] [IsReduced S] [IsLocallyNoetherian S]
    [IsAffine T] [IsReduced T] [IsLocallyNoetherian T]
    [IsAffine U] [IsReduced U] [IsLocallyNoetherian U]
    (e : cartesianStableFamily C f ⟶ cartesianStableFamily E q)
    (a : cartesianStableFamily D f ⟶ cartesianStableFamily F q)

theorem arrow_left (t : Fin m) (r : unit T ≅ markedCotangent C t.castSucc)
    (s : unit U ≅ markedCotangent E t.castSucc) :
    markedCotangentTransition (arrow K L e a) (t.castAdd n)
      (r ≪≫ (K.leftIso t).symm) (s ≪≫ (L.leftIso t).symm) =
      markedCotangentTransition e t.castSucc r s := by
  let J := join (cartesianStableFamily C f) (cartesianStableFamily D f)
  have ht := J.left_transition K (.pull C f) (.pull D f) L (.ofIso e) (.ofIso a) t
    (r ≪≫ (K.leftIso t).symm) (s ≪≫ (L.leftIso t).symm)
  rw [Cartesian.across_pull,Iso.trans_assoc,Iso.trans_assoc,Iso.symm_self_id,
    Iso.symm_self_id,Iso.trans_refl,Iso.trans_refl] at ht
  exact ht

theorem arrow_right (t : Fin n) (r : unit T ≅ markedCotangent D t.castSucc)
    (s : unit U ≅ markedCotangent F t.castSucc) :
    markedCotangentTransition (arrow K L e a) (t.natAdd m)
      (r ≪≫ (K.rightIso t).symm) (s ≪≫ (L.rightIso t).symm) =
      markedCotangentTransition a t.castSucc r s := by
  let J := join (cartesianStableFamily C f) (cartesianStableFamily D f)
  have ht := J.right_transition K (.pull C f) (.pull D f) L (.ofIso e) (.ofIso a) t
    (r ≪≫ (K.rightIso t).symm) (s ≪≫ (L.rightIso t).symm)
  rw [Cartesian.across_pull,Iso.trans_assoc,Iso.trans_assoc,Iso.symm_self_id,
    Iso.symm_self_id,Iso.trans_refl,Iso.trans_refl] at ht
  exact ht

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Separating
