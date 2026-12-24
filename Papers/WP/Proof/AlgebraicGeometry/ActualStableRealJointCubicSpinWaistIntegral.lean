import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistEnergy
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinWaistPeriod
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinNativeTrace

/-! A period and an energy bound on the same actual cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

open Physical OpenSmoothChartArrows MeasureTheory WP.External
local notation "d₀" => WP.dimension g (n + 1)
local notation "hr₁" => stable_succ hr
local notation "J₀" => Index (families hr₁)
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
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

open _root_.AlgebraicGeometry Physical.Holonomy Physical.Holonomy.Goldman
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open scoped MatrixGroups Matrix.Norms.Elementwise
local notation "W" => Deck (Subtype.val (actualWPReference g (n + 1) hr₁))
local notation "SL₂" => SL(2, ℝ)

variable {i : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}
    [Smooth ((domains (stable_succ hr)).curve i
      (complexify (WP.dimension g (n + 1)) x)).prestable.projection]
    (flow : Surface.Path.MarkedFlow (stable_succ hr) i x)

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

local notation "Jv" v:max => SmoothCurves.rotation d₀ v

theorem waist_quadratic_energy (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) {d : W} {A T : SL(2, ℝ)}
    (ha : NormalizesImageAxis (flow.f x).val d A)
    (hp : ∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)
    (hs : physicalLength ((flow.f x).val.hom d) < 1/4)
    (ht : ∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u)
    (v : V) :
    let L := physicalLength ((flow.f x).val.hom d)
    IntegrableOn (flow.waistEnergy T v) (waistRectangle L) ∧
      (∫ p in waistRectangle L, flow.waistEnergy T v p) ≤
        K.N.metrics.curvature 0 i x ![v, Jv v] := by
  obtain ⟨S,he⟩ := K.native_curvature hK hN i flow.valid
  have hi := flow.waist_fibre_injective d A T ha hp hs ht
  rw [he,complex_rotation]
  exact ⟨flow.waist_energy_integrable hc ht v _,flow.waist_energy_le_native S hc ht hi v⟩

theorem waist_period_energy (hK : ActualReflection hr₁ K.J) (hN : GoodPotential hr₁ K.N)
    (hc : MarkedFlow.Control hr₁ i flow) (hx : x ∈ K.strip i) :
    ∃ (d : W) (A T : SL₂),
      let L := physicalLength ((flow.f x).val.hom d)
      NormalizesImageAxis (flow.f x).val d A ∧ (∀ c : W, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d) ∧
      0 < L ∧ L < 1 / 4 ∧ K.moment i x = L ^ 2 / 2 ∧
      (∀ u : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T u))) = A • u) ∧
      (∀ u : ℍ, diskRead T (Axial.diagonal L • u) = flow.deck d (diskRead T u)) ∧
      ∀ v, fderiv ℝ (K.moment i) x v =
        L * (∫ r in (0 : ℝ)..L, 2 * (flow.waistLogQ T v r).re) ∧
        IntegrableOn (flow.waistEnergy T v) (waistRectangle L) ∧
        (∫ p in waistRectangle L, flow.waistEnergy T v p) ≤
          K.N.metrics.curvature 0 i x ![v, Jv v] := by
  obtain ⟨d,A,T,ha,hp,hL,hS,hm,ht,hd,h⟩ := K.waist_quadratic_period flow hc hx
  exact ⟨d,A,T,ha,hp,hL,hS,hm,ht,hd,fun v =>
    ⟨h v,K.waist_quadratic_energy flow hK hN hc ha hp hS ht v⟩⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
