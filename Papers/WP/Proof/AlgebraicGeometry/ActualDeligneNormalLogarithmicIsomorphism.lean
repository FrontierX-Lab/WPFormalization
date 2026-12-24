import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneNormalOverlapExtension
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernFrameIso
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasLineTensorProduct

/-! The actual logarithmic determinant line under stable forgetting. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable Retained.Valuation
open ComplexEtale ComplexEtale.Forget Pieces Clutch.Contract
open Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Normal
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}

open WP.Geometry.Cohomology StableMarkedFamilyOver
open scoped ContDiff
variable [∀ j, LocallyOfFiniteType (Z j).ground]
    (hr : 2 < 2 * g + n) (hZ : chartAtlas Z)
    (F : Projection H Q P) (R : P.Pairs) (S : Q.Pairs)
    (X : DetFrames P) (Y₀ : DetFrames Q)

set_option maxHeartbeats 2200000 in
-- The analytic scalars yield the isomorphism in real atlas coordinates.
include hr hZ in
theorem logarithmic_iso :
    Nonempty (OpenComplexLineFrameIso (detReal S Y₀)
      ((F.matches_log R S X).line.tensor (Collision.markedLine S 0))) := by
  obtain ⟨b⟩ := functions_exist F X Y₀ hr hZ
  refine ⟨⟨fun i z => ((b i).f (complexify e z)).val,?_,fun _ _ _ => Units.ne_zero _,?_⟩⟩
  · intro i
    have h : ContDiffOn ℝ ∞ (fun t => ((b i).f t).val) (Q i).coordinates.domain :=
      fun t ht => (((b i).analytic t ht).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
    exact h.comp (complexify e).contDiff.contDiffOn (Set.mapsTo_preimage _ _)
  intro a z hz
  let G := F.markGerm R a ⟨z,hz⟩
  change detFactor S Y₀ a.i a.j (a.branch.point (complexify e z)) *
      ((b a.i).f (complexify e z)).val =
    (F.realMap R S).transition (detReal R X) a z *
      (Collision.markedLine S 0).changeFrame a z *
      ((b a.j).f (complexify e ((complexify e).symm
        (a.branch.change (complexify e z))))).val
  rw [LocalMap.transition_at _ _ a hz,Collision.markedLine,
    MarkedComplexCharts.changeFrame_eq _ _ _ _ hz,ContinuousLinearEquiv.apply_symm_apply]
  change _ = (detReal R X).changeFrame G.arrow (F.chartMap a.i z) * _ * _
  rw [Projection.ComparisonGerm.det F R G X z]
  exact full_overlap X Y₀ hr hZ F hz G b

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
