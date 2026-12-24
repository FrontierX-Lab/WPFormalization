import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTorusTransport
import Papers.WP.Proof.Local.GenuineCutModuli.ActualOneHoledBoundaryMoment

/-! Integrate the true diagonal gap and retain the orientation factor one half. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

namespace Trinion.Single

open FreeGroup (of)

local notation "Γ" => Subtype.val (Fixed.Source S)
variable {K : NeckCut S r w}

open WP.V5.Local.BasedCarrier
variable {w' : S.Words} {K' : NeckCut S r w'}

open WP.Geometry.HyperbolicGaps.Normal OrderTrace
open WP.V5.Local.Statements

variable (hS : ∀ i, 0 < S.L i) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)
local notation "D" => census hS hd i σ


open WP.V5.Local.BorderedWP WP.V5.Local.CoreCover
open WP.V5.Local.WeilPetersson WP.V5.Local.CoreEndsDictionary
open WP.V5.Stage1.FermiCollar WP.V5.Local.CoreSL WP.V5.Stage1.FGCore
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.Axial

local notation "Δ" => Fixed.lift σ
local notation "Y" => markedImage σ
local notation "δ" => mixedFrickeNativeDeckEquiv σ Δ
local notation "H" => core_invariant (Deck (Y)) Δ
local notation "W" => cuffWall σ i (hS i)
open WP.V5.Local.BorderedWP MeasureTheory OneBoundary
open scoped ENNReal
variable (hr : pantsDimension S.g S.n = 1) (hn : S.n = 1)

include hr hn in
theorem orbit_mass (v : returnOrbits hS hd i σ) :
    (2 : ℝ≥0∞)⁻¹ * returnMass hS hd i σ v =
      ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (originalOneHoledHalfGap (S.L i) t) * ENNReal.ofReal t := by
  rw [returnMass,orbit_integral hS hd i σ hr hn v
    (fun z => ENNReal.ofReal (fourMarkedNormalizedGap (S.L i) 0 (total z)))
    (((fourMarkedNormalizedGap_measurable (S.L i) 0).comp
      (measurable_fst.add measurable_snd)).ennreal_ofReal),
    ← lintegral_const_mul' _ _ (by simp)]
  apply lintegral_congr
  intro t
  simp only [originalOneHoledHalfGap,total,two_mul,div_eq_inv_mul,
    ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2⁻¹ by norm_num),ENNReal.ofReal_inv_of_pos
      (show (0 : ℝ) < 2 by norm_num),ENNReal.ofReal_ofNat,mul_assoc]

include hS hd σ hr hn in
theorem evaluate :
    (actualWPModuliMeasure S.g S.n S.L univ).toReal =
      Real.pi ^ 2 / 12 + S.L i ^ 2 / 48 := by
  obtain ⟨v⟩ := inhabited hS hd i σ hn
  have hs := single hS hd i σ hr hn
  rw [actualWP_one_boundary hS hd i σ hn,interiorMass,
    tsum_eq_single v (fun u hu => (hu (hs.elim u v)).elim),
    orbit_mass hS hd i σ hr hn v]
  exact original_one_holed_halfGap_length_moment _ (hS i).le


end Trinion.Single
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
