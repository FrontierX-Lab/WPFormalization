import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.HigherOrder.V5OverlapConclusionsDefinitions
import Papers.WP.Proof.HigherOrder.V5ActualSourceGaussianAndOverlap

/-! One actual finite marked model simultaneously produces the Gaussian and
Poisson expansions. The overlap and the final common G1 family are conclusions.
No independent existential families or assumed coefficient equalities occur. -/
noncomputable section
open Set Filter MeasureTheory Asymptotics
open scoped Topology BigOperators
namespace WP.V5.Task2.HigherOrder.Remaining3
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

/-- The full source model, normalized Gaussian family and switching overlap
are produced jointly on the actual formulas. Own G1/error/coefficient bounds
are conclusions. The finite-model uniqueness argument is used only for each
fixed marked amplitude and real h; the overlap uses the actual integer cusp
lattice. Complete Stage1 conditional proof; the previously registered GIKM input is inherited. -/
theorem joint_gaussian_coordinates_and_overlap (P : PsiTheory) (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar)
      (Ctilde Cn Bn cp CR DR cR : ℝ) (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ)
      (Cf Bf cprime Hfinal Cexp aexp : ℝ),
      SourceModelCertificate P p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions P p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR cR ∧
      OverlapConclusions P p Ω U L S Bc Yc Z ν0 νstar κ a H D ΩP ΩA A
        Cf Bf cp cprime Hfinal Cexp aexp := by
  exact WP.HigherOrder.V5.actual_source_gaussian_and_overlap P p hp

end WP.V5.Task2.HigherOrder.Remaining3
