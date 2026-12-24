import Papers.WP.Proof.Local.DisjointCarriers.PrescribedPlacedNativeWords
import Papers.WP.Proof.Local.GenuineCutModuli.NativeExactMovingFrame
import Papers.WP.Proof.Local.GenuineCutModuli.NativeMarkedStandardPairs

/-! The same original vertex marking at two geometric parameters supplies
an actual closed homeomorphism respecting all named length and phase data. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.Axial PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.ConformalWitness.CuspDiskFamily

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {X : Type*} {x : X → PositiveLengths r} {ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c}
  {τ : X → Fin r → ℝ}

variable (F : ∀ t, PrescribedGraphFrames W₀ D st (x t) (ρ t) (τ t))
  (q : X → Fin D.components → PSL2)
  (Γ : X → SurfaceGroup) (l : ∀ t, SL2Lift (Deck (Γ t)))
  [∀ t, DiscreteTopology (l t).group] [∀ t, IsCancelSMul (l t).group ℍ]
  (cut : ∀ t, Fin r → PSLAxis (Γ t))
  (hs : ∀ (t : X) (i : Fin r), InjOn (OrbitSurface.projection (l t).group ∘
    (Classes.representative (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t) i)).axis)
    (Ico 0 (Classes.length (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t) i))))
  (hd : ∀ (t : X) (i j : Fin r), i ≠ j → Disjoint
    (Classes.trace (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t) i))
    (Classes.trace (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t) j)))
  (hf : ∀ t, OrbitSurface.area (l t).group univ ≠ ⊤)
  (P : ∀ t, PeripheralSystem (Γ t) n)
  (c : Fin D.components) (z : X → ℍ)

local notation "Δ[" t "]" => (l t).group
local notation "κ[" t "]" => prescribedNativeTuple (Γ t) (l t) (cut t)
local notation "K[" t "]" => orderedCut Δ[t] κ[t]
local notation "Ω[" t "]" => pieceGroup Δ[t] K[t] (z t)
local notation "C[" t "]" => pieceDomain Δ[t] K[t] (z t)
local notation "J[" t "]" => markedIndex Δ[t] K[t] (z t)
local notation "hS[" t "]" => orderedCut_simple Δ[t] κ[t] (hs t)
local notation "hD[" t "]" => orderedCut_disjoint Δ[t] κ[t] (hd t)
local notation "I" => {i : Fin r × Fin 2 // D.edgeVertex i = c}
local notation "S₀" => W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
local notation "R" => (S₀).reference
local notation "p" i:max => (pieceReference W₀ D st c).generator i

variable (hz : ∀ t : X, z t ∈ FiniteCut.cutOpen (l t).group
    (orderedCut (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t))))
  (Q : ∀ t : X, PrescribedPlacedNativeReadout (F t) (q t) (Γ t) (l t) (cut t)
    (hs t) (hd t) (hf t) (peripheralCuspClassEquiv (Γ t) (l t) (P t)) c (z t) (hz t))

set_option maxHeartbeats 900000 in
-- The same reference word is elaborated in the two dependent native deck subgroups.
/-- The named vertex homeomorphism realizes the same original based
word on the original closed cores and both real seam parameters. -/
theorem exists_actual_prescribed_moving_native_piece
    (hLen : ∀ t i, (cut t i).period = (x t).val i)
    (hFrame : ∀ t i j, prescribedCuffDeck W₀ D st (x t) (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (hSign : ∀ s t i j, (F s).sign i j = (F t).sign i j)
    (hP : ∀ t j, ((P t).generator j : PSL2) = placedCuspDeck (ρ := ρ t) (q t) j)
    (s t : X) :
    let μ := (Q s).deck.symm.trans (Q t).deck
    ∃ (H : C[s] ≃ₜ C[t]) (G₀ : ℍ ≃ₜ ℍ), IsotopicToIdentity G₀ ∧
      (∀ (a : Ω[s]) (y : C[s]), (H ⟨a • y.val,pieceDomain_invariant Δ[s] K[s] (z s) a _ y.property⟩).val =
        μ a • (H y).val) ∧
      (∀ (k : I) (a : ℝ),
        H (prescribed_readout_axis (Q s) k a) = prescribed_readout_axis (Q t) k
          (((x t).val k.val.1 / (x s).val k.val.1) * a +
            if k.val.2 = 0 then 0 else τ t k.val.1 - ((x t).val k.val.1 / (x s).val k.val.1) * τ s k.val.1)) ∧
      ∃ y ∈ interior C[s], ∀ᶠ p₀ in 𝓝 y, ∃ hp : p₀ ∈ C[s], (H ⟨p₀,hp⟩).val = G₀ p₀ := by
  intro μ
  let Γ₀ := classicalLift (Deck (R).val) (R).val.property.2
  let _ : DiscreteTopology Γ₀.group := classicalLift_discrete (Deck (R).val) (R).val.property.2
  let _ : IsCancelSMul Γ₀.group ℍ := classicalLift_free (Deck (R).val) (R).val.property.2
  let hΓ₀ := actual_reference_native_finite_area R Γ₀
  obtain ⟨d,hd₀,hd₁,⟨P₀⟩⟩ := (S₀).native_reference_standard_pair
  have hValid : 1 ≤ D.genus c ∨ 1 ≤ D.boundaryCount c := by
    have h := st c
    unfold Stable at h
    omega
  let β := (Q s).sideBoundary.symm.trans (Q t).sideBoundary
  let ψ := (Q s).cusp.symm.trans (Q t).cusp
  have hβ (k : I) : β (boundaryCutLiftComponent Δ[s] K[s] (z s) ((Q s).sideLift k)) =
      boundaryCutLiftComponent Δ[t] K[t] (z t) ((Q t).sideLift k) := by
    rw [← (Q s).sideBoundary_spec,← (Q t).sideBoundary_spec]
    change (Q t).sideBoundary ((Q s).sideBoundary.symm ((Q s).sideBoundary k)) = (Q t).sideBoundary k
    rw [(Q s).sideBoundary.symm_apply_apply]
  have hInj : Injective fun k : I => boundaryCutLiftComponent Δ[t] K[t] (z t) ((Q t).sideLift k) := by
    simpa only [← (Q t).sideBoundary_spec] using (Q t).sideBoundary.injective
  let w := prescribed_readout_word (Q s)
  have hw (j : J[s]) : prescribed_readout_word (Q t) ((Equiv.sumCongr β ψ) j) = w j := by
    cases j with
    | inl j =>
      let word (k : I) := p (k.property ▸ prescribedCuffSlot D k.val.1 k.val.2)
      change word ((Q t).sideBoundary.symm ((Q t).sideBoundary ((Q s).sideBoundary.symm j))) =
        word ((Q s).sideBoundary.symm j)
      exact congrArg word ((Q t).sideBoundary.symm_apply_apply _)
    | inr j =>
      let word (k : {j : Fin n // D.cuspVertex j = c}) :=
        p (k.property ▸ prescribedCuspSlot D k.val)
      change word ((Q t).cusp.symm ((Q t).cusp ((Q s).cusp.symm j))) = word ((Q s).cusp.symm j)
      exact congrArg word ((Q t).cusp.symm_apply_apply _)
  let a (k : I) := p (k.property ▸ prescribedCuffSlot D k.val.1 k.val.2)
  let sig (k : I) := (F s).sign k.val.1 k.val.2
  have hStep (k : I) (p₀ : ℝ) :
      ((Q s).deck (a k) ^ sig k) • (prescribed_readout_axis (Q s) k p₀).val =
        (prescribed_readout_axis (Q s) k (p₀ + (x s).val k.val.1)).val :=
    prescribed_readout_physical_step (Q s) (hFrame s) k p₀
  have hTarget (k : I) (p₀ : ℝ) :
      ((Q t).deck (a k) ^ sig k) • (prescribed_readout_axis (Q t) k p₀).val =
        (prescribed_readout_axis (Q t) k (p₀ + (x t).val k.val.1)).val := by
    rw [show sig k = (F t).sign k.val.1 k.val.2 from hSign s t _ _]
    exact prescribed_readout_physical_step (Q t) (hFrame t) k p₀
  refine exists_exact_native_moving_frames_of_shared_reference Γ₀.group Δ[s] Δ[t]
    d hΓ₀ hd₀ hd₁ K[s] (z s) (hz s) hS[s] hD[s] (hf s) K[t] (z t) (hz t) hS[t] hD[t] (hf t)
    P₀ (Q s).standardPair (Q t).standardPair hValid (Q s).sideLift (Q t).sideLift β hβ hInj ψ R w
    (Q s).deck (Q t).deck (Q s).plane (Q t).plane (Q s).plane_positive (Q t).plane_positive
    (Q s).plane_equivariance (Q t).plane_equivariance ?_ ?_
    (prescribed_readout_axis (Q s)) (prescribed_readout_axis (Q t))
    (prescribed_readout_axis_isometry (Q s)) (prescribed_readout_axis_isometry (Q t))
    (prescribed_readout_axis_range (Q s)) (prescribed_readout_axis_range (Q t))
    (fun k => (x s).val k.val.1) (fun k => (x t).val k.val.1) _
    (fun k => (x s).property k.val.1) (fun k => (x t).property k.val.1) a sig hStep hTarget
  · exact prescribed_readout_word_signed_primitive (Q s) (hLen s) (hFrame s) (P s) rfl (hP s)
  · intro j
    rw [← hw]
    exact prescribed_readout_word_signed_primitive (Q t) (hLen t) (hFrame t) (P t) rfl (hP t) _

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
