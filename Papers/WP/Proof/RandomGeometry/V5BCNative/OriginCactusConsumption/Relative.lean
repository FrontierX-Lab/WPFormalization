import Papers.WP.Proof.RandomGeometry.V5BCNative.Classical.FiniteOriginCactus
import Papers.WP.Proof.RandomGeometry.V5BCNative.OriginLevelDictionary.Relative

/-! Genuine consumption of the ONE exact published finite cactus input.
The original physical/root-zero-label correction is retained exactly. -/
noncomputable section
namespace WP.V5.Brownian.BC.OriginCactusConsumption
open Common OriginCactusProposal OriginLevelDictionary
open WP.V5.Brownian.BC.Geometry

theorem actual_relative_cactus (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (b : GluedSurface (.inl t.val) R.geometry.regular.metric)
    (a : List Bool) (v : Vertex (.inl t.val)) (hv : v.val=some a)
    (u w : Vertex (.inl t.val))
    (hu : ¬(∃ p : List Bool, u.val=some p ∧ a.IsPrefix p))
    (hw : ∃ p : List Bool, w.val=some p ∧ a.IsPrefix p) (z q : Triangle) :
    max 0 (relativeOriginHeight t.val R b (pieceMap (.inl t.val) R.geometry.regular.metric u z)-
      (incomingLabel (.inl t.val) v/2+physicalLabelOffset t.val R b))+
    max 0 (relativeOriginHeight t.val R b (pieceMap (.inl t.val) R.geometry.regular.metric w q)-
      (incomingLabel (.inl t.val) v/2+physicalLabelOffset t.val R b)) ≤
      dist (pieceMap (.inl t.val) R.geometry.regular.metric u z)
        (pieceMap (.inl t.val) R.geometry.regular.metric w q) :=
  OriginLevelDictionary.actual_relative_cactus Classical.published_finite_origin_cactus t R b a v hv u w hu hw z q

theorem actual_relative_height_lower (t : StrictFiniteTree 0) (R : FiniteRealization t.val)
    (b p : GluedSurface (.inl t.val) R.geometry.regular.metric) (D : ℝ) (hD : dist p b≤D) :
    -D≤relativeOriginHeight t.val R b p :=
  OriginLevelDictionary.actual_relative_height_lower Classical.published_finite_origin_cactus t R b p D hD

end WP.V5.Brownian.BC.OriginCactusConsumption
