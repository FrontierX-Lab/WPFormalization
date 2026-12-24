import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPShortReflected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutReflectedMeasurement
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeRotation

/-! Triviality of automorphisms over the punctured neighbourhood of a collision. -/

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


local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)

open WP.V5.Local.Statements

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

theorem point_read (hy : x ∈ U₀) (h : Smooth (Y₁ x).prestable.projection) :
    K.projection i ((R₀).symm x) = K.J.proj (Y₁ x) h := by
  have hy' : (R₀) ((R₀).symm x) ∈ U₀ := by simpa using hy
  have h' : Smooth (Y₁ ((R₀) ((R₀).symm x))).prestable.projection := by
    rwa [ContinuousLinearEquiv.apply_symm_apply]
  have hm : (R₀).symm x ∈ smoothOpen h₁ i := ⟨((select hr).choose i).inside hy',h'⟩
  unfold projection
  rw [K.J.point_eq h₁ _ _ hm]
  generalize_proofs
  congr 1
  rw [ContinuousLinearEquiv.apply_symm_apply]

def Winding : Prop :=
  ∀ (i : Index (families (stable_succ hr))) (x : V), x ∈ (source hr i).coordinates.domain →
    (sectionAt hr t).coord i ((R₀).symm x) = 0 →
    Smooth ((domains hr).curve ((F).onIndex i) ((F).onChart i x)).prestable.projection → ∀ U ∈ 𝓝 x,
    ∀ᶠ y in 𝓝 x, y ∈ (source hr i).coordinates.domain →
      ∀ (_ : Smooth ((domains h₁).curve i y).prestable.projection) (m : X₀),
      K.projection i ((R₀).symm y) = π₀ m →
      ∃ (k : ℕ) (b : ℝ → V) (H : ℝ → ℂ),
        0 < k ∧ Continuous b ∧ Function.Periodic b (k : ℝ) ∧
        (∀ s, b s ∈ U ∧ b s ∈ (source hr i).coordinates.domain ∧
          Smooth ((domains h₁).curve i (b s)).prestable.projection ∧
          K.projection i ((R₀).symm (b s)) = π₀ (pairTurn h₁ 0 t.succ s m)) ∧
        Continuous H ∧ (∀ s, Complex.exp (H s) = (sectionAt hr t).coord i ((R₀).symm (b s))) ∧
        ∀ s, H (s + k) = H s + (k:ℂ) * (2 * (Real.pi:ℂ) * Complex.I)

theorem winding (hK : ActualReflection h₁ K.J) : K.Winding := by
  intro j z hj hz hs U hU
  have hstable : 2 < 2 * g + (n + 1 - 2) := by simpa using K.stable
  filter_upwards [reflected_turns hr j hstable hj t hz hs K.J hK U hU]
    with y hy hu h m hm
  obtain ⟨k,b,H,hk,hb,hp,hb',hH⟩ := hy hu h m ((K.point_read j hu h).symm.trans hm)
  refine ⟨k,b,H,hk,hb,hp,?_,hH⟩
  intro s
  obtain ⟨h₀,h₁',hs',he⟩ := hb' s
  exact ⟨h₀,h₁',hs',(K.point_read j h₁' hs').trans he⟩

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
