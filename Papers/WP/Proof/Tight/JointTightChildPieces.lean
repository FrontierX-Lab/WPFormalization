import Papers.WP.Proof.Tight.JointTightLabelledCuts

/-! Inherited boundaries on ordinary cuts, with precisely the original
cusps unprotected. All measures remain the physical WP measures. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightChildPieces

open Set Function MeasureTheory External
open scoped ENNReal
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.Critical WP.Critical.CutGraphData TightLabelledCuts TightMoments

variable {n k : ℕ} (D : MulticurveCutData n k)

abbrev Edge (c : Fin D.components) := {j : Fin k × Fin 2 // D.edgeVertex j = c}
abbrev Cusp (c : Fin D.components) := {j : Fin n // D.cuspVertex j = c}

def order (c : Fin D.components) :
    Fin (degree D c + cuspCount D c) ≃ Fin (D.boundaryCount c) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Fintype.equivFin (Edge D c)).symm
    (Fintype.equivFin (Cusp D c)).symm).trans
      ((Equiv.sumComm _ _).trans (Fintype.equivFin (D.Boundary c))))

lemma edge (c : Fin D.components) (i : Fin (degree D c)) :
    order D c (Fin.castAdd (cuspCount D c) i) =
      Fintype.equivFin (D.Boundary c) (.inr ((Fintype.equivFin (Edge D c)).symm i)) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

lemma cusp (c : Fin D.components) (i : Fin (cuspCount D c)) :
    order D c (Fin.natAdd (degree D c) i) =
      Fintype.equivFin (D.Boundary c) (.inl ((Fintype.equivFin (Cusp D c)).symm i)) := by
  rw [order, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

lemma identify (c : Fin D.components) (x : Fin k → ℝ) :
    inheritedCutLengths D c (fun _ => 0) x ∘ order D c =
      Fin.append (lengths D x c) (fun _ : Fin (cuspCount D c) => 0) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [comp_apply, edge, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_left]
    rfl
  | right i =>
    rw [comp_apply, cusp, inheritedCutLengths, Equiv.symm_apply_apply, Fin.append_right]
    rfl

variable (x : PositiveLengths k)

def inherited (c : Fin D.components) := inheritedCutLengths D c (fun _ => 0) x.val

lemma nonnegative (c : Fin D.components) (i : Fin (D.boundaryCount c)) :
    0 ≤ inherited D x c i := by
  unfold inherited inheritedCutLengths
  cases (Fintype.equivFin (D.Boundary c)).symm i with
  | inl j => exact le_rfl
  | inr e => exact (x.property e.val.1).le

abbrev Child (c : Fin D.components) :=
  actualWPModuli (D.genus c) (D.boundaryCount c) (inherited D x c)

abbrev measure (c : Fin D.components) :=
  actualWPModuliMeasure (D.genus c) (D.boundaryCount c) (inherited D x c)

def pieces (c : Fin D.components) : Set (Child D x c) :=
  CuspMask.region (inherited D x c) (order D c) (degree D c)

variable (hs : ∀ c, Stable (D.genus c) (degree D c))

include hs in
lemma stable (c : Fin D.components) : Stable (D.genus c) (D.boundaryCount c) := by
  have h := hs c
  rw [boundaryCount_eq]
  unfold Stable at *
  omega

include hs in
lemma read (c : Fin D.components) :
    MeasurableSet (pieces D x c) ∧
      ((measure D x c) (pieces D x c)).toReal =
        tightVolume jointTightRegions (D.genus c) (degree D c) (cuspCount D c)
          (lengths D x.val c) (fun _ => 0) :=
  CuspKernel.measure_pull (hs c)
    (CuspMask.pull (stable D hs c) _ (nonnegative D x c) (hs c)
      (lengths D x.val c) (order D c) (identify D c x.val))

def test (L : ℝ) : (∀ c, Child D x c) → ℝ≥0∞ :=
  (Set.pi univ (pieces D x)).indicator (fun _ => cutLengthTest k L x.val)

include hs in
lemma measurable_test (L : ℝ) : Measurable (test D x L) :=
  measurable_const.indicator
    (MeasurableSet.pi Set.countable_univ fun c _ => (read D x hs c).1)

set_option maxHeartbeats 1300000 in
-- The original WP product measures depend on the inherited boundary order.
include hs in
theorem integral (L : ℝ) :
    (∫⁻ y, test D x L y ∂Measure.pi (measure D x)) =
      cutLengthTest k L x.val * ENNReal.ofReal (childMass D x.val) := by
  classical
  let μ := measure D x
  let U := pieces D x
  have hf (c : Fin D.components) (A : Set (Child D x c)) : μ c A ≠ ∞ :=
    CuspDefect.full_finite (stable D hs c) (nonnegative D x c) A
  let _ (c : Fin D.components) : IsFiniteMeasure (μ c) :=
    ⟨lt_top_iff_ne_top.mpr (hf c univ)⟩
  have hp (s : Finset (Fin D.components)) :
      (∏ c ∈ s, μ c (U c)) = ENNReal.ofReal (∏ c ∈ s, (μ c (U c)).toReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (hf a (U a)), ih]
  change (∫⁻ y, (Set.pi univ U).indicator (fun _ => cutLengthTest k L x.val) y ∂Measure.pi μ) = _
  rw [lintegral_indicator (MeasurableSet.pi Set.countable_univ fun c _ => (read D x hs c).1),
    setLIntegral_const, Measure.pi_pi, hp]
  unfold childMass
  congr 2
  exact Finset.prod_congr rfl fun c _ => (read D x hs c).2

end WP.V5.GenuineChildCut.TightChildPieces
end
