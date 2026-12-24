import Papers.WP.Proof.AlgebraicGeometry.ActualTrinionDivisorFlatCechCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex

/-! A bounded flat Čech complex for the original positive marked divisor
over the actual affine base. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The ordered Čech complex on an actual finite affine cover of the
original positive Cartier line is bounded and termwise flat. -/
theorem exists_actualSingleMarkDivisor_flatOrderedCechCover {R : Type} [CommRing R]
    {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n) (k : Fin n) :
    let M := (affineGroundModuleSheafFunctor F.prestable.projection).obj
      (actualSingleMarkDivisorLine F k)
    ∃ (m : ℕ) (U : Fin m → F.prestable.curve.Opens),
      iSup U = ⊤ ∧ (∀ i, IsAffineOpen (U i)) ∧
        (∀ j, Module.Flat R ((actualFiniteOrderedCechComplex M U).X j)) ∧
        ∀ j, m ≤ j → Subsingleton ((actualFiniteOrderedCechComplex M U).X j) := by
  let X := F.prestable.curve
  let q := F.prestable.projection
  let : IsProper q := F.prestable.proper
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  obtain ⟨m,U,hCov,hU,hFrame⟩ := exists_actualSingleMarkDivisor_finiteAffineFrames F k
  refine ⟨m,U,hCov,hU,?_,actualFiniteOrderedCechComplex_bounded _ U⟩
  intro j
  apply actualFiniteOrderedCechComplex_flat
  intro s _
  have hAff : IsAffineOpen (⨅ i, U (s i)) := IsAffineOpen.iInf (fun i => hU (s i))
  exact actualSingleMarkDivisor_framedSubopenSections_flat F k
    (iInf_le (fun i => U (s i)) 0) hAff (hFrame (s 0)).some

end WP.AlgebraicGeometry.MarkedCurves
