import Papers.WP.Proof.Spectral.Joint.RankedBasis
import Papers.WP.Proof.Spectral.Joint.RankedLowSpan
import Papers.WP.Proof.Spectral.Huang.ActualDomination.SourceEigenExpansion
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Realization

/-! The complete, ranked subquarter eigensystem on the original quotient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.AmbientSpectral
open WP.V5.Spectral WP.V5.Spectral.ActualLowFamily WP.V5.Spectral.ActualDomination
open scoped UpperHalfPlane MatrixGroups

universe u v w
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (hG : SourceGraphCertificates W)
    (st : ∀ g n, G.Moduli g n (fun _ => 0) → WP.Stable g n)

/-- The representative of the mode at each positive rank on the actual surface. -/
def rankedEigenfunction (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
    (A.model g n X).surface.Point → ℂ :=
  let h := st g n X
  let l := sourceLift W g n h X
  let a := hG g n h X
  sourceEigenvector (A.model g n X).surface (hc g n X) (B.regularity g n h X)
    l (B.geometry g n h X) (B.areaCompatibility g n h X) a
    (rankedVector l.group a j) ((rankedValue l.group a j).getD 0)

set_option maxHeartbeats 1200000 in
-- Transport the full orthonormal basis through the same measured quotient isometry.
/-- Realize the ranks by actual PDE solutions, including their full multiplicities. -/
def rankedRealization (S : SpectralGeometry H)
    (hr : ∀ g n (X : G.Moduli g n (fun _ => 0)) j,
      S.positiveEigenvalue X j = rankedSourceValue W hG X j) :
    AmbientSpectralRealization A S := by
  have eqv (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) (j : ℕ) :
      S.positiveEigenvalue X j =
        rankedValue (sourceLift W g n (st g n X) X).group (hG g n (st g n X) X) j := by
    rw [hr, rankedSourceValue, dite_eq_left (st g n X)]
  refine ⟨rankedEigenfunction W hG st, ?_, ?_, ?_, ?_, ?_⟩
  · intro g n X j x hj
    let h := st g n X
    rw [eqv] at hj
    simp only [rankedEigenfunction, hj, Option.getD_some]
    exact sourceEigenvector_equation _ _ _ _ _ _ _ (rankedVector_mem _ _ hj)
  · intro g n X i j x y hi hj
    rw [eqv] at hi hj
    simp only [rankedEigenfunction, hi, hj, Option.getD_some]
    exact (sourceEigenvector_inner _ _ _ _ _ _ _
      (rankedVector_mem _ _ hi) (rankedVector_mem _ _ hj)).trans (rankedVector_inner _ _ hi hj)
  · intro g n X j x hj
    have hp := S.positive X j x hj
    rw [eqv] at hj
    simp only [rankedEigenfunction, hj, Option.getD_some]
    exact sourceEigenvector_integral_zero _ _ _ _ _ _ _ (rankedVector_mem _ _ hj) hp
  · intro g n X t _
    simp_rw [hr]
    exact rankedSourceValue_finite W hG g n X t
  · intro g n X x φ hp hlt hφ
    let h := st g n X
    let l := sourceLift W g n h X
    let a := hG g n h X
    obtain ⟨z,hz,he⟩ := source_eigenfunction_preimage (A.model g n X).surface
      (hc g n X) (B.regularity g n h X) l (B.geometry g n h X)
      (B.areaCompatibility g n h X) a φ hφ
    obtain ⟨c,hc',hs⟩ := ranked_expansion l.group a (mem_mode_span l.group a hp hlt hz)
    refine ⟨c, fun j hj => (eqv g n X j).trans (hc' j hj), ?_⟩
    apply source_eigenfunction_expansion _ _ _ _ _ _ φ hφ z he (rankedVector l.group a)
      (rankedEigenfunction W hG st g n X) c hs
    intro j hj
    have hv := hc' j hj
    simp only [rankedEigenfunction, show rankedValue (sourceLift W g n (st g n X) X).group
      (hG g n (st g n X) X) j = some x from hv, Option.getD_some]
    exact sourceEigenvector_ae _ _ _ _ _ _ _ (rankedVector_mem _ _ hv)

end WP.V5.Task2.CriticalMoving.Wrappers
