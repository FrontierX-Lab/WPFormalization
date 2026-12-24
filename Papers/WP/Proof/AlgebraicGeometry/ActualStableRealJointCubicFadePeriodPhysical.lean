import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriodMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePeriodCylinder
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutMixedDense

/-! The Hamiltonian pairing on horizontal circles of the physical cylinder. -/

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

open scoped UpperHalfPlane
open Surface.Path Physical.Holonomy.Goldman.Periods.Filling.Developing

/-- The normalized cylinder and current are obtained from the smooth marked family at the point. -/
def waistPeriods (i : J₀) (x : V) : Prop :=
  ∃ (_ : Smooth ((domains hr₁).curve i (complexify d₀ x)).prestable.projection)
    (flow : MarkedFlow hr₁ i x) (hc : MarkedFlow.Control hr₁ i flow)
    (τ : V) (d : W) (A T : SL₂),
    let L := physicalLength ((flow.f x).val.hom d)
    K.connection i x ![τ] = 1 ∧
    (∀ v, K.bending i x ![τ, v] = 0) ∧
    (∀ v, K.N.metrics.curvature 0 i x ![τ, v] = -fderiv ℝ (K.moment i) x v) ∧
    NormalizesImageAxis (flow.f x).val d A ∧ K.moment i x = L ^ 2 / 2 ∧
    (∀ z : ℍ, flow.U x (flow.F.symm (diskLift flow.b.toSL2R (diskRead T z))) = A • z) ∧
    (∀ z : ℍ, waistLine T z L = flow.deck d (waistLine T z 0)) ∧
    ∀ (z : ℍ) (v : V),
      K.N.metrics.curvature 0 i x ![τ, v] = -L *
        ∫ r in (0 : ℝ)..L,
          trace (generator A) (fderiv ℝ (flow.Z hc v) (waistLine T z r) (deriv (waistLine T z) r))

theorem waist_periods (hx : x ∈ K.strip i)
    (hn : liouville (K.N.metrics.curvature 0 i x) ≠ 0) :
    K.waistPeriods i x := by
  let _ := hx.1.2.2
  obtain ⟨flow, hc⟩ := controlled_flow hr₁ i x hx.1.2
  obtain ⟨τ, d, A, hτ, hb, hQ, ha, he, hp⟩ := K.strip_period flow hc hx hn
  obtain ⟨T, ht, hd⟩ := flow.waist_matrix d A ha
  let L := physicalLength ((flow.f x).val.hom d)
  have hz (z : ℍ) : waistLine T z L = flow.deck d (waistLine T z 0) := by
    have h₀ : Axial.diagonal 0 • z = z := by
      apply UpperHalfPlane.ext
      rw [Axial.diagonal_smul, UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
      simp
    rw [waistLine, waistLine, h₀]
    exact hd z
  exact ⟨_, flow, hc, τ, d, A, T, hτ, hb, hQ, ha, he, ht, hz,
    fun z => hp _ (waist_line_smooth T z) (fun _ => diskRead_mem _ _) L (hz z)⟩

theorem waist_periods_dense (hx : x ∈ K.strip i) :
    ∃ᶠ y in 𝓝 x, y ∈ K.strip i ∧ K.waistPeriods i y := by
  let C := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hn := dense_rank (sectionFN (F₁) K.waist) C K.J _ K.cuffs i x hx.1.2
  exact (hn.and_eventually ((K.strip_open i).eventually_mem hx)).mono
    fun _ hy => ⟨hy.2, K.waist_periods hy.2 hy.1⟩

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
