import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNTwistDetector

/-! Recover smooth equal-length displacements from a separating family of observations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

namespace Observation

variable {I : Type}

theorem readout (S : Test) (a : I → X₀ → ℝ) (ha : Varies F S a)
    (hinj : ∀ x y, (∀ i, a i x = a i y) → x = y)
    (hu : ∀ u x, (u, x) ∈ S → ContinuousAt u x) : Readout F S := by
  intro u x hx v y hy hs
  let t := fun p : V × V => raw F (v p.2) - raw F (u p.1)
  have hc : Continuous (raw F) :=
    continuous_snd.comp (continuous_subtype_val.comp F.chart.continuous)
  have ht : ContinuousAt t (x,y) := (hc.continuousAt.comp
    ((hu v y hy).comp (x := (x,y)) continuousAt_snd)).sub
      (hc.continuousAt.comp ((hu u x hx).comp continuousAt_fst))
  let f := fun i : I × L₀ => translated F u (a i.1) i.2
  let g₁ := fun (i : I × L₀) (w : V) => a i.1 (shift F (v w) i.2)
  have hf (i : I × L₀) : ContDiffAt ℝ 1 (f i) (x,t (x,y)) :=
    regular_translate F S a ha _ _ hx _ _ _
  have hg (i : I × L₀) : ContDiffAt ℝ 1 (g₁ i) y :=
    (ha v y hy i.1 i.2).comp (f := fun w => (w,i.2)) y
      (contDiffAt_id.prodMk contDiffAt_const)
  have he (p : V × V) (hp : logs D (u p.1) = logs D (v p.2)) (i : I × L₀) :
      f i (p.1,t p) = g₁ i p.2 := by
    change a i.1 (shift F (u p.1) (t p + i.2)) = _
    rw [shift_add,show shift F (u p.1) (t p) = v p.2 from shift_gap F _ _ hp]
  obtain ⟨φ,hφ,hq⟩ := extract (E := V) (H := L₀) (I := I × L₀) f g₁ x y t ht hf hg (he (x,y) hs)
    (detects F S a ha hinj u x hx (t (x,y)))
  exact ⟨φ,hφ,hq.mono fun p h hp => h (he p hp)⟩

theorem global_of_observations (J' : Identification g C) (N : Scalar hr L) (S : Test)
    (h : Lifts hr D J' N S) (hp : ∀ i, ∀ x ∈ smoothOpen hr i, N.Positive i x)
    (hs : SmoothLengths D S) (a : I → X₀ → ℝ) (ha : Varies F S a)
    (hinj : ∀ x y, (∀ i, a i x = a i y) → x = y)
    (hu : ∀ u x, (u, x) ∈ S → ContinuousAt u x) :
    ∃ B : BorderedWP.ClassicalFNCoordinates D L, J'.ByPotentials hr B N :=
  by_potentials hr F J' N S h hp (readout F S a ha hinj hu) hs

end Observation

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
