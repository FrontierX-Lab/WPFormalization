import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkContinuous
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkMeridian
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowEndpoint

/-! A marked uniformization respecting the chosen forgetful contraction. -/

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
local notation "T₁" => Fin (WP.dimension g (n + 1))

open Developing WP.V5.Spectral.ActualCuspCountProof
local notation "Ref" => CompleteSurface (Subtype.val (R₁))
local notation "pr₀" => referenceProjection (R₁)
local notation "κ" j:max => referenceCentre (P₁) j

set_option maxHeartbeats 680000 in
-- A germ representative at every label for the precise filling selected by uniformization.
theorem begin_track (B : Lift hr C) [Smooth B.source.prestable.projection]
    {z : M₀} (hz : B.point = z.point) :
    ∃ (u : Raw) (e : UniformizedBy h₁ B.source u) (E : Ref ≃ₜ M₀) (L : ℍ ≃ₜ ℍ),
      (∀ i, PositiveGerm E (κ i)) ∧ E (κ 0) = z ∧
      (∀ t : Fin n, E (κ t.succ) = Surface.marked hr t) ∧
      (∀ d : β, ∀ x, L ((d : PSL2) • x) = u.val.hom d • L x) ∧
      ∃ K : M₀ ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ CompleteSurface (markedImage u),
        (∀ w, K.symm w = forgetPoint hr B (e.choose.symm w)) ∧
        ∀ x, K (E (pr₀ x)) = (op u) (L x) := by
  obtain ⟨E,_,_,_,_,hE,_,_,hb⟩ := Surface.Path.start h₁ B.source
  obtain ⟨ρ,L,he,ho,hf,hu⟩ := signed_marking (P₁) (hE 0) (fun i => Or.inl (hE i))
  have hc := marked_ends (P₁) L hu
  let u : Raw := ⟨ρ,(actual_zero_mixedAdmissible_iff (P₁) ρ).mpr (admissible (P₁) ρ L he ho hc)⟩
  obtain ⟨T,hT,hT'⟩ := projected_filling u E L he hc hf
  have e : UniformizedBy h₁ B.source u := ⟨T,fun i => by rw [← hb.1 i,hT]⟩
  obtain ⟨K,hK,hK',hQ⟩ := old_coordinate hr B u e hz
  let E' := E.trans (T.trans K.symm).toHomeomorph
  have H (x) : K (E' x) = T (E x) := K.apply_symm_apply _
  refine ⟨u,e,E',L,?_,K.injective ((H _).trans ((hT _).trans hK.symm)),
    fun j => K.injective ((H _).trans ((hT _).trans (hK' j).symm)),he,K,hQ,
    fun x => (H _).trans (hT' x)⟩
  intro j
  filter_upwards [hE j] with x hx
  exact (((T.trans K.symm).contMDiff (E x)).of_le (by simp)).comp x hx

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
