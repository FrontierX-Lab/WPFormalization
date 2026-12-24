import Papers.WP.Proof.Local.OriginalDartTrace
import Papers.WP.Proof.Local.MarkedSignedScale
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualPhysicalContourGridPhase

/-! The actual signed label clock reads the index at the left end of every grid cell. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.CyclicReroot
open Common HeadBlob VertexRoot FiniteForestCoding
open WP.V5.Brownian.BC.Geometry

open scoped unitInterval
open OrdinaryOffspring.MarkedSpatialShape

theorem signedIndex_grid (t : FiniteTree) (i : PhysicalContourRank t) :
    signedIndex t (contourGridPhase i) = i := by
  let D := (finiteContourEdgeVisits t).length
  have hD : 0 < (D : ℝ) := Nat.cast_pos.mpr i.isLt.bot_lt
  have hh : (D : ℝ) * (1 - (i.val : ℝ) / D) = ((D - i.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub i.isLt.le]
    field_simp
    rfl
  apply Fin.ext
  change min (D - ⌈(D : ℝ) * (1 - (i.val : ℝ) / D)⌉₊) (D - 1) = i.val
  rw [hh,Nat.ceil_natCast]
  have : i.val < D := i.isLt
  omega

theorem signedValue_grid (N : ℕ) (t : FiniteTree) (i : PhysicalContourRank t) :
    signedValue N t (contourGridPhase i) = signedScale N * physicalDartTrace t i := by
  rw [signedValue,signedValue_label,signedIndex_grid,physicalDartTrace_eq_visit]
  rfl

theorem signedValue_reroot (N : ℕ) (t : FiniteTree) (ht : StrictAdmissible 0 t.1 t.2)
    (k : ℕ) (r : PhysicalContourRank t)
    (hr : afterLeafSuccessorsVertices t.1 k (physicalContourIndexedDart t r).1 = .inl ())
    (s : I) :
    let i := signedIndex (physicalLeafReroot t k) s
    signedValue N (physicalLeafReroot t k) s =
      signedValue N t (contourGridPhase (physicalLeafRerootOldRank t k r i)) -
        signedValue N t (contourGridPhase r) := by
  intro i
  rw [signedValue_grid,signedValue_grid,← mul_sub,← physicalDartTrace_reroot t ht k r hr i,
    signedValue,signedValue_label,physicalDartTrace_eq_visit]
  rfl

end WP.V5.Brownian.BC.CyclicReroot
