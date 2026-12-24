import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Relabel the product thresholds on the original moduli quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n}
  {τ : Equiv.Perm (Fin n)}

open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal Surgery

theorem pair_relabel (r : PeripheralRelabelling P τ) (L : Fin n → ℝ)
    (i j : Fin n) (x : BorderedWP.Moduli P L) :
    pairMoment i j (r.moveModuli P L x) = pairMoment (τ i) (τ j) x := by
  induction x using Quot.ind with
  | _ ρ =>
  let e := r.deck
  let σ := r.move P L ρ
  change pairMoment i j (toModuli σ) = pairMoment (τ i) (τ j) (toModuli ρ)
  have hconj (k : Fin n) (a : Deck G.val) :
      pslConjugateOrInverse (P.generator (τ k)) (e a) ↔
        pslConjugateOrInverse (P.generator k) a := by
    have h : pslConjugateOrInverse (P.generator (τ k)) (e (P.generator k)) :=
      r.peripheral k
    constructor
    · intro ha
      have h' := pslConjugateOrInverse_equivalence.trans
        (pslConjugateOrInverse_equivalence.symm h) ha
      simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map e.symm h'
    · exact fun ha => pslConjugateOrInverse_equivalence.trans h
        (pslConjugateOrInverse_map e ha)
  have hlen (b a : Deck G.val) :
      physicalLength (σ.val.hom (b * a)) = physicalLength (ρ.val.hom (e b * e a)) := by
    rw [← map_mul e]
    rfl
  apply le_antisymm
  · have hl := (pairMoment_bounds i j (toModuli σ)).2
    have h := (pairMoment_iff i j σ hl).mp le_rfl
    apply (pairMoment_iff (τ i) (τ j) ρ hl).mpr
    intro a b ha hb
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← hlen]
    exact h a b ((hconj i a).mp ha) ((hconj j b).mp hb)
  have hl := (pairMoment_bounds (τ i) (τ j) (toModuli ρ)).2
  have h := (pairMoment_iff (τ i) (τ j) ρ hl).mp le_rfl
  apply (pairMoment_iff i j σ hl).mpr
  intro a b ha hb
  rw [hlen]
  exact h (e a) (e b) ((hconj i a).mpr ha) ((hconj j b).mpr hb)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
