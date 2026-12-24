import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapMarkedBadCount
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.OneWaistIndex

/-! The chosen native planar child's unique positive waist is its
original boundary label. No reordering of the child's moduli measure
is used to identify this length vector. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set
open scoped UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.DenseCapCount
open WP.External WP.RandomGeometry WP.V5.DenseGeometry
open WP.V5.GenuineChildCut
open WP.V5.Stage1.SinglePlanar

private theorem planar_star_leaf_lengths_at_last (k : ℕ) (L : ℝ) :
    generalPlanarStarLeafLengths k L = oneBoundaryLengthsAt (Fin.last k) L := by
  funext i
  refine Fin.addCases ?_ ?_ i
  · intro a
    have ha : Fin.castAdd 1 a ≠ Fin.last k := by
      intro h
      have hval := congrArg Fin.val h
      exact a.isLt.ne (by simpa only [Fin.val_castAdd,Fin.val_last] using hval)
    simp [generalPlanarStarLeafLengths,oneBoundaryLengthsAt,ha]
  · intro j
    have hj : Fin.natAdd k j = Fin.last k := by
      apply Fin.ext
      simp [Fin.val_natAdd]
    rw [generalPlanarStarLeafLengths,Fin.append_right,oneBoundaryLengthsAt,hj,ite_eq_left rfl]

variable {P : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n k : ℕ}

/-- The canonical cusp-first boundary indices for this one cap are
identified with the original physical child indices by its cut shape. -/
def originalCapBoundaryIndexEquiv (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :
    Fin (k+1) ≃ Fin ((T.cut o.val).boundaryCount (originalCapOrbitChild T o)) :=
  (generalPlanarStarLeafLengthIndexEquiv g n 1 (fun _ => k) (generalPlanarOrbitLabel T o) 0).trans
    ((generalPlanarOrbitLabelIso T o).boundaryIndexEquiv (Fin.succ (0:Fin 1)))

def originalCapWaistIndex (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) :
    Fin ((T.cut o.val).boundaryCount (originalCapOrbitChild T o)) :=
  originalCapBoundaryIndexEquiv T o (Fin.last k)

theorem original_cap_child_boundary_lengths_at_waist
    (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k)) (x : Fin 1 → ℝ) :
    (T.cut o.val).boundaryLengths x (originalCapOrbitChild T o) =
      oneBoundaryLengthsAt (originalCapWaistIndex T o) (x 0) := by
  let I := generalPlanarOrbitLabelIso T o
  let e := generalPlanarStarLeafLengthIndexEquiv g n 1 (fun _ => k) (generalPlanarOrbitLabel T o) 0
  let E := originalCapBoundaryIndexEquiv T o
  have hReindex := congrArg (fun f => f ∘ e) (I.boundaryLengths_reindex x (Fin.succ (0:Fin 1)))
  have hLengths : (T.cut o.val).boundaryLengths x (originalCapOrbitChild T o) ∘ E =
      oneBoundaryLengthsAt (Fin.last k) (x 0) := by
    exact hReindex.trans ((generalPlanarStar_leaf_lengths g n 1 (fun _ => k)
      (generalPlanarOrbitLabel T o) x 0).trans (planar_star_leaf_lengths_at_last k (x 0)))
  funext i
  obtain ⟨j,rfl⟩ := E.surjective i
  have h := congrFun hLengths j
  change (T.cut o.val).boundaryLengths x (originalCapOrbitChild T o) (E j) =
    oneBoundaryLengthsAt (E (Fin.last k)) (x 0) (E j)
  change (T.cut o.val).boundaryLengths x (originalCapOrbitChild T o) (E j) =
    oneBoundaryLengthsAt (Fin.last k) (x 0) j at h
  rw [h]
  simp only [oneBoundaryLengthsAt,E.injective.eq_iff]

/-- The conditional WP law of the original cap keeps its own physical
length and its own boundary labels in the quadratic defect of (O.1). -/
theorem original_cap_child_opening_quadratic_defect
    (hk : 2 ≤ k) (o : OriginalCapOrbit T (g:=g) (n:=n) (k:=k))
    (x : PositiveLengths 1) :
    let D := T.cut o.val
    let c := originalCapOrbitChild T o
    let L := x.val 0
    let p := WP.External.cuspVolume G 0 (D.boundaryCount c) /
      WP.External.wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
    0 ≤ 1-p ∧ 1-p ≤ L^2/16 := by
  dsimp only
  rw [original_cap_orbit_child_genus,original_cap_child_boundary_lengths_at_waist]
  apply htsphere_boundary_quadratic_remainder_at P G
  · rw [original_cap_orbit_child_boundary_count]
    omega
  · exact (x.property 0).le

end WP.V5.DenseCapCount
