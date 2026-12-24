import Papers.WP.Proof.Local.PrimitiveWindowDefinitions
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeCompactCoherentLift
import Papers.WP.Proof.Geometry.NativeCoherentLift.NativeTruncatedFibreGraph

/-! One ordinary Stage1 classical input. Culler, Adv.Math.59(1986),
Corollary2.3 (printedp67), for discrete torsion-free PSL₂(C) groups,
restricted along the closed real inclusion PSL₂(R)→PSL₂(C). Every SL₂(C)
preimage of a real PSL₂(R) matrix is ± that real matrix, so the lift has
real entries. Neither finite generation/covolume nor peripheral trace signs
are required. Patterson §5 Theorem1 pp130–131 independently verifies the
finite-area real cases, with/without parabolics, under his stated hypotheses.
The exact normal scope and the real-restriction derivation are in SOURCES.md.
-/
noncomputable section
open scoped MatrixGroups
namespace WP.V5.Stage1.CoherentLift.Classical
open WP.V5.Local WP.V5.Local.Representation

set_option warningAsError false in
/-- Ordinary coherent real lift existence. This is an independently sourced
classical result, not a paper-specific recording/limit/interface assertion. -/
theorem exists_real_lifting_hom (Γ : Subgroup PSL2) [DiscreteTopology Γ]
    (hTF : TorsionFree Γ) :
    ∃ «σ» : Γ →* SL(2, ℝ), ∀ a : Γ,
      (QuotientGroup.mk («σ» a) : PSL2) = (a : PSL2) := by
  classical
  by_cases hCompact : CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF))
  · letI := hCompact
    exact exists_real_lifting_hom_of_compact_native_quotient hTF
  · exact exists_real_lifting_hom_of_native_noncompact Γ hTF hCompact

end WP.V5.Stage1.CoherentLift.Classical
