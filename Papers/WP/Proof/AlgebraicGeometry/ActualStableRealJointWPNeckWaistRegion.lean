import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistWindow
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistNodes

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ hr)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)))
    (τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0)
    (hτ : ∀ w b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))

def Reflected (τ : Raw → Raw) (k : X₁ → (Q).Orbits) : Prop :=
  Continuous k ∧ (∀ x : X₁, ∃ r : Raw, toMarkedClass (τ r) = x ∧ k x = rawPoint hr r) ∧
  ∀ (x : X₁) (r : Raw), toModuli (τ r) = forgetMarking (P₁) 0 x → k x = rawPoint hr r

def WaistRegion (k : X₁ → (Q).Orbits) (ε δ : ℝ) (A : Set (Q).Orbits) : Prop :=
  ∃ W, AtlasLocal hr t W ∧
    ∀ m, k m ∈ A → ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
      (j : I₁), cuff D j m < δ →
      (∀ a, k (waistTurn F j a m) ∈ W) ∧
      (ε ≤ PM m → AtlasZero hr t (fun a => k (waistTurn F j a m)))

include he hτ in
theorem waist_region (T : ℍ ≃ₜ ℍ) (hT : IsotopicToIdentity (T.trans vertical))
    (ht : ∀ (a : β) z, T ((a : PSL2) • z) = (s a : PSL2) • T z)
    (hs : 2 < 2 * g + (n + 1 - 2)) (ε : ℝ) (hε : 0 < ε)
    (k : X₁ → (Q).Orbits) (hk : Reflected hr τ k)
    (w : (Q).Orbits) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ A ∈ 𝓝 w, WaistRegion hr t k ε δ A := by
  obtain ⟨W, hW, hL, hA⟩ := atlas_window hr t s he τ hτ hs ε hε w
  obtain ⟨⟨i, x, hx⟩, rfl⟩ := (Q).orbit_surjective w
  obtain ⟨δ, hδ, hd⟩ := waist_near_nodes hr i hx W hW s T hT ht he τ hτ
  obtain ⟨U, hU, ho, hu⟩ := _root_.mem_nhds_iff.mp hd
  have hn := (orbitPatch_open hr i ho).mem_nhds
    (show (Q).orbit ⟨i, x, hx⟩ ∈ orbitPatch hr i U from ⟨x, hu, hx, rfl⟩)
  refine ⟨δ, hδ, _, inter_mem hn hW, W, hL, ?_⟩
  rintro m ⟨⟨y, hy, hiy, hym⟩, hm⟩ D F j hj
  obtain ⟨u, h₁', h₂'⟩ := hk.2.1 m
  obtain ⟨hs', he'⟩ := rawPoint_lift hr i hiy (h₂'.symm.trans hym.symm)
  have H (a) : k (waistTurn F j a m) ∈ W := by
    obtain ⟨v, hv, hv'⟩ := hk.2.1 (waistTurn F j a m)
    obtain ⟨hs'', he''⟩ := (raw_orbit hr v).choose_spec
    let z := (raw_orbit hr v).choose
    rw [hv']
    apply hU hy hiy hs' u he' D F j (by rw [h₁']; exact hj) a
      z.1 z.2.val z.2.property hs'' v he''
    rw [h₁']
    exact congrArg (forgetMarking (P₁) 0) hv
  refine ⟨H, fun h => hA u (h₂' ▸ hm) ?_ _ H⟩
  rwa [h₁']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
