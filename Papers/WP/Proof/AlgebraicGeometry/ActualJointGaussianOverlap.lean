import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.JointGaussianOverlapStatements
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining3.GaussianCoordinateStatements
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicCloseActual

/-! Normalized Gaussian coordinates and integer overlap on the joint source. -/

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)

namespace WP.V5.Task2.HigherOrder.Remaining3
open WP WP.HigherOrder WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2

theorem joint_wp_gaussian_coordinates_and_overlap (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ)
      (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar)
      (Ctilde Cn Bn cp CR DR cR : ℝ) (ΩP ΩA : Set ℂ) (A : ℕ → ℂ → ℂ)
      (Cf Bf cprime Hfinal Cexp aexp : ℝ),
      SourceModelCertificate jointTheory p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions jointTheory p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR
        cR ∧
      OverlapConclusions jointTheory p Ω U L S Bc Yc Z ν0 νstar κ a H D ΩP ΩA A
        Cf Bf cp cprime Hfinal Cexp aexp :=
  joint_gaussian_coordinates_and_overlap jointTheory p hp

theorem joint_wp_gaussian_coordinates_complete (p : ℕ) (hp : 1 ≤ p) :
    ∃ (Ω U : Set ℂ) (L : ℕ → ℂ → ℂ) (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ)
      (Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H : ℝ),
    ∃ (D : GaussianOrdinaryData p Ω U S Bc Yc νstar) (Ctilde Cn Bn cp CR DR cR : ℝ),
      SourceModelCertificate jointTheory p Ω U L S Bc Yc xν Qν Z
        Cfe Bfe cFE κ rsrc R ν0 νstar d η τ a0 a c cPhase Camp Cpo Bpo C H ∧
      0 < cp ∧ cp < κ/2 ∧ cp ≤ cR*νstar/2 ∧ 2*cp < 1 ∧
      2*cp*Real.log (Real.exp 1/(2*cp)) < a ∧
      GaussianConclusions jointTheory p Ω U L S Bc Yc νstar Bfe κ τ a H D Ctilde Cn Bn cp CR DR
        cR :=
  gaussian_coordinates_complete jointTheory p hp

end WP.V5.Task2.HigherOrder.Remaining3
