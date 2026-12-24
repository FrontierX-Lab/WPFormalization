import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCriticalMirror
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairOpen

/-! Product holonomy thresholds are unchanged by the common cuff reflection. -/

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

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P 0 M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P 0
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Idx" => Index (families hr)

variable {u u' : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P 0}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


open WP.V5.Local.ConformalWitness.ScreenedFiniteCap


open Reflection Filling.Developing.Mirror
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal


open Surgery

theorem pair_mirror (e : MulAut Word) (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))
    (ρ σ : Raw) (hh : ∀ a : Word, σ.val.hom a = reflectingPSL (ρ.val.hom (e a))) (i j : Fin n) :
    pairMoment i j (toModuli σ) = pairMoment i j (toModuli ρ) := by
  have hconj (k : Fin n) (a : Word) :
      pslConjugateOrInverse (P.generator k) (e a) ↔ pslConjugateOrInverse (P.generator k) a := by
    have h : pslConjugateOrInverse (P.generator k) (e (P.generator k)) := by
      obtain ⟨t, ht⟩ := isConj_iff.mp (he k)
      exact ⟨t, Or.inr ht.symm⟩
    constructor
    · intro ha
      have h' := pslConjugateOrInverse_equivalence.trans
        (pslConjugateOrInverse_equivalence.symm h) ha
      simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map e.symm h'
    · exact fun ha => pslConjugateOrInverse_equivalence.trans h
        (pslConjugateOrInverse_map e ha)
  have hlen (b a : Word) :
      physicalLength (σ.val.hom (b * a)) = physicalLength (ρ.val.hom (e b * e a)) := by
    rw [hh, map_mul e, mirror_length]
  apply le_antisymm
  · have hl := (pairMoment_bounds i j (toModuli σ)).2
    have h := (pairMoment_iff i j σ hl).mp le_rfl
    apply (pairMoment_iff i j ρ hl).mpr
    intro a b ha hb
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [← hlen]
    exact h a b ((hconj i a).mp ha) ((hconj j b).mp hb)
  have hl := (pairMoment_bounds i j (toModuli ρ)).2
  have h := (pairMoment_iff i j ρ hl).mp le_rfl
  apply (pairMoment_iff i j σ hl).mpr
  intro a b ha hb
  rw [hlen]
  exact h (e a) (e b) ((hconj i a).mpr ha) ((hconj j b).mpr hb)

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
