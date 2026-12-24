import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNLogLengthSection

/-! Relative twist readouts give a coherent family of origins on the whole positive cone. -/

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

theorem local_of_sections (S : Test) (h : Readout F S) (hs : SmoothLengths D S)
    (hc : ∀ l, SectionAt D S l) : Local F S := by
  intro l
  obtain ⟨u,σ,hσ⟩ := hc l
  obtain ⟨U,hU,ho,hl⟩ := mem_nhds_iff.mp hσ
  let o := raw F ∘ u ∘ σ
  refine ⟨U,o,ho,hl,?_,?_⟩
  · intro z hz
    have hu := (hU hz).2.1.comp (hU hz).2.2.1.continuousAt
    have ht : Continuous (raw F) :=
      continuous_snd.comp (continuous_subtype_val.comp F.chart.continuous)
    exact ht.continuousAt.comp hu
  intro v y hy hx
  let f := logs D ∘ v
  have hf := logs_regular F _ _ (hs v y hy)
  obtain ⟨hu,_,hd,he⟩ := hU hx
  obtain ⟨φ,hφ,hq⟩ := h u _ hu v y hy he
  have hg : ContDiffAt ℝ 1 (fun z => (σ (f z),z)) y :=
    (hd.comp y hf).prodMk contDiffAt_id
  apply (hφ.comp (f := fun z => (σ (f z),z)) y hg).congr_of_eventuallyEq
  filter_upwards [hg.continuousAt.eventually hq,
    hf.continuousAt.eventually (ho.eventually_mem hx)] with z hz hz'
  exact (hz (hU hz').2.2.2).symm

theorem global_of_sections (S : Test) (h : Readout F S) (hs : SmoothLengths D S)
    (hc : ∀ l, SectionAt D S l) :
    ∃ B : BorderedWP.ClassicalFNCoordinates D L,
      ∀ u x, (u,x) ∈ S → ContDiffAt ℝ 1 (coords B ∘ u) x :=
  global F S (local_of_sections F S h hs hc) hs

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
