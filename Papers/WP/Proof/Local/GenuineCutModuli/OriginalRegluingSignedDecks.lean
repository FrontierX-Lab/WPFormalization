import Papers.WP.Proof.Local.GenuineCutModuli.MarkedRegluingAlongDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedSeamDeckReadout

/-! The original signed primitive seam words are read from the one
ambient oriented marking, with each original edge kept in order. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

open Set Function Filter _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing

open MarkedCut

open WP.V5.Local.FN WP.Topology WP.Geometry.HyperbolicCusps PrimitiveAxisBridge ConvexDomain GlobalFactory PhysicalCuspLabels
open WP.Geometry.HyperbolicGaussBonnet WP.External WP.External.HyperbolicPacking
open WP.V5.GenuineChildCut WP.V5.Local.MarkedReference
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily

variable (Δ Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
  (η : Fin r → Classes.Primitive Λ) (ji : Injective η)
  (js : ∀ e, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ (η e)).axis)
    (Ico 0 (Classes.length Λ (η e))))
  (jd : ∀ i j, i ≠ j → Disjoint (Classes.trace Λ (η i)) (Classes.trace Λ (η j)))
  (jf : OrbitSurface.area Λ univ ≠ ⊤) (γ : Fin n ≃ ParabolicCuspClass Λ)

local notation "D" => cutData Δ κ hi hs hd hf β
local notation "E" => cutData Λ η ji js jd jf γ

universe u v w
variable {P₀ : WP.PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}

local notation "p" e:max => (deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck
local notation "q" e:max => (deckEquiv Λ).symm (Classes.representative Λ (η e)).deck

/-- The oriented reglued ambient marking carries every literal primitive
seam word to the prescribed original signed conjugacy class. -/
theorem exists_marked_original_regluing_signed_decks
    (b : MulticurveCutData.Isomorphism D E) (W₀ : ClassicalWPSource B)
    (st : ∀ c : Fin (D).components, WP.Stable ((D).genus c) ((D).boundaryCount c)) :
    ∃ (H : OrbitSurface Δ ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Δ ≃* Λ),
      IsotopicToIdentity G ∧ (∀ y, OrbitSurface.projection Λ (G y) = H (OrbitSurface.projection Δ y)) ∧
      (∀ (δ : Δ) y, G (δ • y) = M δ • G y) ∧
      ∀ e : Fin r, ∃ a : Λ, M (p e) = a * (if b.flip e then (q e)⁻¹ else q e) * a⁻¹ := by
  obtain ⟨H,G,M,hIso,hProj,hDeck,hAxis,_⟩ :=
    exists_marked_original_regluing Δ Λ κ hi hs hd hf β η ji js jd jf γ b W₀ st
  refine ⟨H,G,M,hIso,hProj,hDeck,fun e => ?_⟩
  exact original_oriented_seam_deck_readout Δ Λ (κ e) (η e) (b.flip e) G M hDeck
    (fun t => (hProj ((Classes.representative Δ (κ e)).axis t)).trans (hAxis e t))

end WP.Geometry.HyperbolicModel.FiniteCut.OppositeRegluing
