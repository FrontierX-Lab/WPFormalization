import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSingleRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanImmersion

/-! The true inverse FN chart is regular, including at a critical value of a family. -/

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
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open SmoothCurves
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

local notation "P₀" => actualWPPeripheral g n hr
local notation "D₀" => actualWPPants g n hr

variable (F₀ : ClassicalFNCoordinates (actualWPPants g n hr) L)
  {r : RealModel (WP.dimension g n) → MarkedRepresentation (actualWPPeripheral g n hr) L}

local notation "Z₁" => BorderedWP.toMarkedClass ∘ r
local notation "A₀" => intrinsicFN F₀

theorem coordinate_inverse (q : X₀) :
    ∃ h : V → X₀, Function.LeftInverse h (coords F) ∧
      ContDiffAt ℝ 1 (coords F ∘ h) (coords F q) := by
  let _ : Nonempty X₀ := ⟨q⟩
  let h := Function.invFun (coords F)
  have hi : Function.LeftInverse h (coords F) :=
    Function.leftInverse_invFun (coords_measurable F).injective
  refine ⟨h, hi, contDiffAt_id.congr_of_eventuallyEq ?_⟩
  obtain ⟨hl, ht⟩ := split_projections (g := g) (n := n) (coords F q)
  have hs : ContinuousAt (split g n) (coords F q) :=
    (hl.prodMk ht).continuousAt
  have hm : split g n (coords F q) ∈ fnPositiveCone g n := by
    rw [coords, MeasurableEquiv.apply_symm_apply]
    exact (F.chart q).property
  filter_upwards [hs.eventually ((fnPositiveCone_open g n).eventually_mem hm)] with y hy
  let p := F.chart.symm ⟨split g n y, hy⟩
  have he : coords F p = y := by simp [coords, p]
  rw [← he, Function.comp_apply, hi p, id_eq]

theorem inverse_represented (hd : d₀ = 1) (q : MarkedClass (P₀) L) :
    ∃ h : V → MarkedClass (P₀) L, Function.LeftInverse h (coords (A₀)) ∧
      Represented h (coords (A₀) q) := by
  obtain ⟨h, hi, hc⟩ := coordinate_inverse (A₀) q
  exact ⟨h, hi, (single_represented_iff F₀ hd).mpr hc⟩

theorem coordinate_kernel (hd : d₀ = 1) (hu : Regular r x)
    (j : Fin d₀) (v : V) (hv : fderiv ℝ (coords (A₀) ∘ (Z₁)) x v = 0) :
    ∃ X, velocity hu v = cob (r x) X := by
  obtain ⟨Q⟩ := pair_nonempty F₀ j
  obtain ⟨h, hi, hh⟩ := inverse_represented F₀ hd ((Z₁) x)
  have hc := (intrinsic_regular F₀ (represented_raw hu)).differentiableAt one_ne_zero
  apply observation_cob Q hu
  intro k
  have hk := (hh.observation Q k).differentiableAt one_ne_zero
  have he : (fun z => Q.read k (toMarkedClass (r z))) =
      (fun y => Q.read k (h y)) ∘ (coords (A₀) ∘ (Z₁)) := by
    funext z
    simp only [Function.comp_apply, hi _]
  rw [he, fderiv_comp x hk hc, ContinuousLinearMap.comp_apply, hv, map_zero]

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
