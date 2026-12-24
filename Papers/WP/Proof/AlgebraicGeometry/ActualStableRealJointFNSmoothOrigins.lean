import Mathlib.Geometry.Manifold.PartitionOfUnity
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPhysicalPaths

/-! Gluing twists by a partition on log lengths. -/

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
local notation "L₀" => Fin (pantsDimension g n) → ℝ

open scoped Manifold
namespace Origin

variable {d : ℕ}
local notation "E" => (Fin d → ℝ)
variable (ρ : SmoothPartitionOfUnity (Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ) univ)
  (o : (Fin d → ℝ) → (Fin d → ℝ) → Fin d → ℝ)

def average (x : E) : E := ∑ i ∈ ρ.finsupport x, ρ i x • o i x

theorem average_local {x y : E} (h : ρ.finsupport y ⊆ ρ.fintsupport x) :
    average ρ o y = ∑ i ∈ ρ.fintsupport x, ρ i y • o i y := by
  refine Finset.sum_subset h fun i _ hi => ?_
  have hz : ρ i y = 0 := not_not.mp fun hn => hi ((ρ.mem_finsupport y).mpr hn)
  rw [hz,zero_smul]

theorem average_continuous (h : ∀ i, ∀ x ∈ tsupport (ρ i), ContinuousAt (o i) x) :
    Continuous (average ρ o) := by
  rw [continuous_iff_continuousAt]
  intro x
  have he : average ρ o =ᶠ[𝓝 x] fun y => ∑ i ∈ ρ.fintsupport x, ρ i y • o i y :=
    (ρ.eventually_finsupport_subset x).mono fun _ hz => average_local ρ o hz
  refine ContinuousAt.congr ?_ he.symm
  refine tendsto_finsetSum _ fun i hi => ?_
  exact (ρ i).contMDiff.continuous.continuousAt.smul (h i x ((ρ.mem_fintsupport_iff x i).mp hi))

theorem average_regular {m : ℕ} (f g : RealModel m → E) (x : RealModel m)
    (hf : ContDiffAt ℝ 1 f x)
    (hg : ∀ i, f x ∈ tsupport (ρ i) → ContDiffAt ℝ 1 (fun z => g z - o i (f z)) x) :
    ContDiffAt ℝ 1 (fun z => g z - average ρ o (f z)) x := by
  have he : (fun z => g z - average ρ o (f z)) =ᶠ[𝓝 x]
      fun z => ∑ i ∈ ρ.fintsupport (f x), ρ i (f z) • (g z - o i (f z)) := by
    filter_upwards [hf.continuousAt.eventually (ρ.eventually_finsupport_subset (f x))] with z hz
    simp only [smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,
      ρ.sum_finsupport' (f z) (mem_univ _) hz,one_smul,average_local ρ o hz]
  refine ContDiffAt.congr_of_eventuallyEq ?_ he
  refine ContDiffAt.sum fun i hi => ?_
  have hw : ContDiff ℝ 1 (ρ i) :=
    (contMDiff_iff_contDiff.mp (ρ i).contMDiff).of_le (by simp)
  exact (hw.contDiffAt.comp x hf).smul (hg i ((ρ.mem_fintsupport_iff (f x) i).mp hi))

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
