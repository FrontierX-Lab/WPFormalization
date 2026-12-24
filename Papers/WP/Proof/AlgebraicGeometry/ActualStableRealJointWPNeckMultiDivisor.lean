import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMultiSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleCenteredTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWitness
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetArcRank
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetProductCoordinate

/-! Smooth old fibres are dense along each actual collision divisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C
open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge
namespace Cycles

variable (i : Index (families (stable_succ hr))) {x : Model (WP.dimension g (n + 1))}
local notation "m₀" => Projection.onChart (F) i
local notation "idx" => Projection.onIndex (F) i
local notation "A" => Pieces.curve (P) (idx)
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))


local notation "Y₁" y:max => Pieces.curve (domains (h₁)) i y
open Filling.Developing.Mirror

local notation "ψ₀" => complexify (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P₁ 0
local notation "N₀" => BorderedWP.Moduli P₁ 0
local notation "π₀" => forgetMarking P₁ 0


open WP.V5.Local.CoreMarking WP.V5.Local.BorderedSource ShortExit

local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 M₁
local notation "B₁" => MappingClass (P₁) M₁
local notation "T₁" t:max => pairTurn h₁ 0 (Fin.succ t)
local notation "Pants" => ReferencePants (R₁) (P₁) g
local notation "Ve" => RealModel (WP.dimension g (n+1))

open Physical.Holonomy Physical.Origin.Observation

theorem smooth_divisor (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0) :
    ∃ᶠ y in 𝓝 x, y ∈ U₀ ∧ (sectionAt hr t).coord i ((R₀).symm y) = 0 ∧
      Smooth (A (m₀ y)).prestable.projection := by
  have ef (y : V) : (sectionAt hr t).coord i ((R₀).symm y) = (F).density i t y :=
    congrArg ((F).density i t) ((R₀).apply_symm_apply y)
  rw [ef] at hz
  have hc := ((F).zero_iff hr i t hx).mp hz
  have hk := Arc.collision_rank hr (F) (atlas h₁) (comparisons hr) i hx t hc
  obtain ⟨v,hv,hw⟩ := (F).density_transverse hr (atlas hr) (atlas h₁) i hx t hz
  obtain ⟨p,hp,hx',_⟩ := Transverse.pair_inverse (Collision.dimension_succ hr)
    ((F).analytic i x hx) ((F).analytic_density i t x hx) hk v hv hw
  have hm := smooth_frequent hr (idx) ((F).mapsChart i hx)
  intro hn
  have h : ∀ᶠ z in 𝓝 (m₀ x), (z,(0 : ℂ)) ∈
      p '' {y | y ∈ U₀ ∧ ¬ (y ∈ U₀ ∧ (sectionAt hr t).coord i ((R₀).symm y) = 0 ∧
        Smooth (A (m₀ y)).prestable.projection)} := by
    have ht : Tendsto (fun z => (z,(0 : ℂ))) (𝓝 (m₀ x)) (𝓝 (p x)) := by
      simp only [hp,hz]
      exact tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ht.eventually (p.image_mem_nhds hx'
      (inter_mem ((Q i).coordinates.isOpen.mem_nhds hx) hn))
  obtain ⟨z,hs,y,⟨hy,hny⟩,he⟩ := (hm.and_eventually h).exists
  rw [hp] at he
  have he' : m₀ y = z := congrArg Prod.fst he
  exact hny ⟨hy,(ef y).trans (congrArg Prod.snd he), he'.symm ▸ hs⟩
end Cycles
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
