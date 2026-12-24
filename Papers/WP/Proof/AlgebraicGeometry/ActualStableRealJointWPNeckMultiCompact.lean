import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiDifference
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTraceDomain

/-! A uniform weight bound on compact chart subsets, with no auxiliary cutoff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

theorem finite_centered_nodes (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) (i : J₀)
    (L : Set V) (hL : IsCompact L) (hi : L ⊆ (Y₀).chart i) :
    ∃ S : Finset (K.PhasePatch i), (∀ p ∈ S, p.CenteredPatch) ∧
      ∀ x ∈ L, (sectionAt hr t).coord i x = 0 →
        ∃ p ∈ S, ∀ᶠ y in 𝓝 x, p.weight y = 1 := by
  classical
  let z := (sectionAt hr t).coord i
  have hc : ContinuousOn z L := ((sectionAt hr t).smooth i).continuousOn.mono hi
  have ht : IsCompact (L ∩ z ⁻¹' {0}) :=
    hL.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed hL.isClosed isClosed_singleton) Set.inter_subset_left
  let U := fun p : K.PhasePatch i =>
    _root_.interior {y | p.CenteredPatch ∧ p.weight y = 1}
  have hu : L ∩ z ⁻¹' {0} ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨p,hd,hp⟩ := K.centered_patch_nodes hK i x (hi hx.1) hx.2 hreturn
    exact Set.mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (hp.mono fun _ hy => ⟨hd,hy⟩)⟩
  obtain ⟨S,hS⟩ := ht.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine ⟨S.filter PhasePatch.CenteredPatch,fun _ h => (Finset.mem_filter.mp h).2,?_⟩
  intro x hx hz
  obtain ⟨p,hp,hq⟩ := Set.mem_iUnion₂.mp (hS ⟨hx,hz⟩)
  have hy : ∀ᶠ y in 𝓝 x, p.CenteredPatch ∧ p.weight y = 1 := mem_interior_iff_mem_nhds.mp hq
  exact ⟨p,Finset.mem_filter.mpr ⟨hp,hy.self_of_nhds.1⟩,hy.mono fun _ h => h.2⟩

theorem centered_band_nodes (hK : ActualReflection hr₁ K.J)
    (hreturn : TurnsNearAll hr t) (i : J₀)
    (L : Set V) (hL : IsCompact L) (hi : L ⊆ (Y₀).chart i) :
    ∃ S : Finset (K.PhasePatch i), (∀ p ∈ S, p.CenteredPatch) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ L, y ∈ interior hr i →
        K.moment i y < ε → 1 / 2 < K.patchSum S y := by
  obtain ⟨S,hc,hS⟩ := K.finite_centered_nodes hK hreturn i L hL hi
  refine ⟨S,hc,?_⟩
  have h := compact_small (a := -(1/2)) (S := interior hr i) hL (K.moment i)
    (fun y => -(K.patchSum S y)) (by
      intro x hx
      by_cases hz : (sectionAt hr t).coord i x = 0
      · obtain ⟨p,hp,hp'⟩ := hS x hx hz
        left
        filter_upwards [hp'.filter_mono nhdsWithin_le_nhds] with y hy
        have he : p.weight y ≤ K.patchSum S y :=
          Finset.single_le_sum (f := fun q : K.PhasePatch i => q.weight y)
            (fun q _ => (q.bounds y).1) hp
        linarith
      obtain ⟨r,hr',hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads i
        (x := x) (hi hx) t hz
      exact Or.inr ⟨r,hr',hh.filter_mono (nhdsWithin_mono _ (fun _ h => h.2))⟩)
  filter_upwards [h] with ε he y hy hsm hm
  exact neg_lt_neg_iff.mp (he y hy hsm hm)

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
