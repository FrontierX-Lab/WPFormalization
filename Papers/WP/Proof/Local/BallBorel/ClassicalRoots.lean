import Papers.WP.Proof.Local.BallBorel.NonellipticTraceProof
import Papers.WP.Proof.Local.BallBorel.PrimitiveRootProof
import Papers.WP.Proof.Local.Representation.Chabauty

/-! Independently classical Fuchsian inputs, stated on the ACTUAL PSL group.
Their precise source derivations are recorded in SOURCES.md. No finite-window,
generation, quotient-ball or statistical assertion is an external input. -/

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BallBorel.ClassicalRoots
open WP.V5.Local WP.V5.Local.Representation

/-- Ordinary cyclic-centralizer corollary for a discrete torsion-free Fuchsian
group. A generator of the centralizer is primitive in the ambient group;
reverse its orientation when necessary to obtain a positive power.
Walkden, Hyperbolic Geometry, Props. 25.2.3--25.2.5, printed p. 142. -/
theorem exists_primitive_positive_power (Gamma : Subgroup PSL2)
    [DiscreteTopology Gamma] (hTF : TorsionFree Gamma)
    (a : PSL2) (ha : a ∈ Gamma) (hne : a ≠ 1) :
    ∃ b : PSL2, IsPrimitiveIn Gamma b ∧ ∃ m : ℕ, 0 < m ∧ b ^ m = a := by
  exact WP.V5.Local.PrimitiveRootProof.exists_primitive_positive_power Gamma hTF a ha hne

/-- An elliptic element of a Fuchsian group has finite order. Torsion-freeness
therefore excludes trace absolute value below two for any actual SL lift.
The identity class has the two representatives ±I, both with abs trace 2.
Walkden, Hyperbolic Geometry (2019), Prop. 17.2.1 and the trace classification. -/
theorem abs_trace_ge_two (Gamma : Subgroup PSL2) [DiscreteTopology Gamma]
    (hTF : TorsionFree Gamma) (A : SL(2, ℝ))
    (hA : (QuotientGroup.mk A : PSL2) ∈ Gamma) :
    2 ≤ |Matrix.trace A.val| := by
  exact WP.V5.Local.NonellipticTraceProof.abs_trace_ge_two Gamma hTF A hA

end WP.V5.Local.BallBorel.ClassicalRoots
