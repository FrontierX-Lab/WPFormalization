import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicReroot.All

/-! Literal finite angle-array re-association for one step along the true
leftmost path, using all coordinate blocks and the proved local head map.
No cut-cell/admissibility/geometric-law assertion is a field. -/
noncomputable section
open MeasureTheory
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry Common VertexRoot

def moveHead (l r a : Shape) :
    ((ℝ × ℝ) × (Coordinates l × Coordinates r)) × Coordinates a ≃ᵐ
      Coordinates l × ((ℝ × ℝ) × (Coordinates r × Coordinates a)) :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl (ℝ × ℝ)).prodCongr MeasurableEquiv.prodAssoc).trans
    (MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Coordinates r × Coordinates a))).trans
      MeasurableEquiv.prodAssoc)))

theorem moveHead_measurePreserving (l r a : Shape) : MeasurePreserving (moveHead l r a) := by
  exact volume_preserving_prodAssoc.comp
    (((Measure.measurePreserving_swap (μ := (volume : Measure (ℝ × ℝ)))
      (ν := (volume : Measure (Coordinates l)))).prod
        (MeasurePreserving.id (volume : Measure (Coordinates r × Coordinates a)))).comp
    (volume_preserving_prodAssoc.symm.comp
    (((MeasurePreserving.id (volume : Measure (ℝ × ℝ))).prod volume_preserving_prodAssoc).comp
      volume_preserving_prodAssoc)))

def turnBranch (l r a : Shape) :
    Coordinates (.node () l r) × Coordinates a ≃ᵐ Coordinates l × Coordinates (.node () r a) :=
  ((WP.V5.BC.splitBranch l r).prodCongr (MeasurableEquiv.refl (Coordinates a))).trans
    ((moveHead l r a).trans
    (((MeasurableEquiv.refl (Coordinates l)).prodCongr
      (angleEquiv.prodCongr (MeasurableEquiv.refl (Coordinates r × Coordinates a)))).trans
    ((MeasurableEquiv.refl (Coordinates l)).prodCongr (WP.V5.BC.splitBranch r a).symm)))

theorem turnBranch_measurePreserving (l r a : Shape) : MeasurePreserving (turnBranch l r a) := by
  exact ((MeasurePreserving.id (volume : Measure (Coordinates l))).prod
    (WP.V5.BC.measurePreserving_splitBranch r a).symm).comp
    (((MeasurePreserving.id (volume : Measure (Coordinates l))).prod
      (rotateAngles_measurePreserving.prod
        (MeasurePreserving.id (volume : Measure (Coordinates r × Coordinates a))))).comp
    ((moveHead_measurePreserving l r a).comp
      ((WP.V5.BC.measurePreserving_splitBranch l r).prod
        (MeasurePreserving.id (volume : Measure (Coordinates a))))))

end WP.V5.Brownian.BC.CyclicReroot
