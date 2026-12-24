import Papers.WP.Proof.Local.DisjointCarriers.ReferenceMovingNativePiece
import Papers.WP.Proof.Local.DisjointCarriers.ActualMovingReferenceRegluingFromPieces

/-! The actual native moving piece comparisons give precisely the
closed-piece maps required by the original variable-length seam charts. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.Axial PhysicalCuspLabels WP.Geometry.HyperbolicCusps
open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof

variable {n r : ℕ} {D : MulticurveCutData n r}
  {Rᵥ : Fin D.components → CofiniteSurfaceGroup}
  {Pᵥ : ∀ c, PeripheralSystem (Rᵥ c).val (D.boundaryCount c)}
  {X : Type*} [TopologicalSpace X] {x : X → PositiveLengths r}
  {ρ : ∀ t c, BorderedWP.MarkedRepresentation (Pᵥ c) (D.boundaryLengths (x t).val c)}
  {τ : X → Fin r → ℝ}

open PrescribedGraphFrames (extend_moving_closed_piece extend_moving_closed_piece_apply)

variable (F : ∀ t, ReferencePantsGraphFrames D (x t) Pᵥ (ρ t) (τ t))
  (q : Fin D.components → C(X, PSL2))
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
  (z : X → Fin D.components → ℍ)

local notation "Δ[" t "]" => (l t).group
local notation "κ[" t "]" => prescribedNativeTuple (Γ t) (l t) (cut t)
local notation "J[" t "]" => orderedCut Δ[t] κ[t]
local notation "N[" t ";" c "]" => pieceDomain Δ[t] J[t] (z t c)
local notation "qAt[" t "]" => (fun c => q c t)
local notation "A[" t ";" c "]" => ((F t).nativeGeometry qAt[t]).interior c
local notation "K[" t ";" c "]" => closure A[t;c]
local notation "V[" e "]" => D.edgeVertex e
local notation "U[" t ";" c ";" a "]" => (q c t * (ρ t c).val.hom a * (q c t)⁻¹)

variable (hz : ∀ t c, z t c ∈ FiniteCut.cutOpen (l t).group
    (orderedCut (l t).group (prescribedNativeTuple (Γ t) (l t) (cut t))))
  (Q : ∀ t c, ReferencePlacedNativeReadout (F t) (fun c => q c t) (Γ t) (l t) (cut t)
    (hs t) (hd t) (hf t) (peripheralCuspClassEquiv (Γ t) (l t) (P t)) c (z t c) (hz t c))

set_option maxHeartbeats 900000 in
-- The two families of native core subtypes are compared with the placed piece subtypes.
include Q in
/-- The original moving pieces realize both actual seam maps and supply
an oriented open germ in any specified one of the original chambers. -/
theorem exists_actual_prescribed_moving_closed_pieces
    (U : ∀ c, ReferencePants (Rᵥ c) (Pᵥ c) (D.genus c))
    (hClosed : ∀ t c, N[t;c] = K[t;c]) (hInterior : ∀ t c, interior N[t;c] = A[t;c])
    (hLen : ∀ t i, (cut t i).period = (x t).val i)
    (hFrame : ∀ t i j, prescribedReferenceCuffDeck D (x t) Pᵥ (ρ t) i j ^ (F t).sign i j =
      physicalAxisTranslation ((F t).frame i j) ((x t).val i))
    (hSign : ∀ s t i j, (F s).sign i j = (F t).sign i j)
    (hP : ∀ t j, ((P t).generator j : PSL2) = placedCuspDeck (ρ := ρ t) qAt[t] j)
    (root : Fin D.components) (s t : X) :
    ∃ (H : ∀ c, K[s;c] ≃ₜ K[t;c]) (G₀ : ℍ ≃ₜ ℍ), IsotopicToIdentity G₀ ∧
      MovingReferencePieceMaps F q s t (fun c => extend_moving_closed_piece (H c)) ∧
      ∃ p ∈ A[s;root], ∀ᶠ y in 𝓝 p, extend_moving_closed_piece (H root) y = G₀ y := by
  choose T G₀ hG₀ hEquiv hAxis hGerm using fun c =>
    exists_actual_prescribed_moving_native_piece F (fun t c => q c t) Γ l cut hs hd hf P c
      (fun t => z t c) (fun t => hz t c) (fun t => Q t c) (U c) hLen hFrame hSign hP s t
  let H (c : Fin D.components) : K[s;c] ≃ₜ K[t;c] :=
    (Homeomorph.setCongr (hClosed s c).symm).trans
      ((T c).trans (Homeomorph.setCongr (hClosed t c)))
  let M (c : Fin D.components) := extend_moving_closed_piece (H c)
  have hValue (c : Fin D.components) (y : ℍ) (hy : y ∈ N[s;c]) :
      M c y = (T c ⟨y,hy⟩).val :=
    extend_moving_closed_piece_apply (H c) (hClosed s c ▸ hy)
  refine ⟨H,G₀ root,hG₀ root,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro c
    rw [continuousOn_iff_continuous_domRestrict]
    have hM : K[s;c].domRestrict (M c) = fun y => (H c y).val :=
      funext fun y => extend_moving_closed_piece_apply (H c) y.property
    rw [hM]
    exact continuous_subtype_val.comp (H c).continuous
  · intro c y hy
    rw [extend_moving_closed_piece_apply (H c) hy]
    exact (H c ⟨y,hy⟩).property
  · intro c a y hy
    change M c (U[s;c;a] • y) = U[t;c;a] • M c y
    have hs' : y ∈ N[s;c] := hClosed s c ▸ hy
    have hAct (u : X) (p₀ : ℍ) : (Q u c).deck a • p₀ = U[u;c;a] • p₀ := by
      change ((Q u c).deck a : SL(2, ℝ)) • p₀ = _
      rw [← mk_smul,(Q u c).deck_project]
    have h := hEquiv c ((Q s c).deck a) ⟨y,hs'⟩
    have he : ((Q s c).deck.symm.trans (Q t c).deck) ((Q s c).deck a) = (Q t c).deck a := by
      rw [MulEquiv.trans_apply,MulEquiv.symm_apply_apply]
    rw [he] at h
    have hys : (Q s c).deck a • y ∈ N[s;c] :=
      pieceDomain_invariant Δ[s] J[s] (z s c) ((Q s c).deck a) _ hs'
    rw [← hAct s y,hValue c _ hys,hValue c _ hs']
    exact h.trans (hAct t _)
  · intro e a
    let k : {i : Fin r × Fin 2 // D.edgeVertex i = V[(e,0)]} := ⟨(e,0),rfl⟩
    change M (V[(e,0)]) (prescribed_readout_axis (Q s (V[(e,0)])) k a).val = _
    have h := congrArg Subtype.val (hAxis (V[(e,0)]) k a)
    rw [hValue (V[(e,0)]) _ (prescribed_readout_axis (Q s (V[(e,0)])) k a).property]
    simpa [k,prescribed_readout_axis] using h
  · intro e a
    let k : {i : Fin r × Fin 2 // D.edgeVertex i = V[(e,1)]} := ⟨(e,1),rfl⟩
    change M (V[(e,1)]) (prescribed_readout_axis (Q s (V[(e,1)])) k a).val = _
    have h := congrArg Subtype.val (hAxis (V[(e,1)]) k a)
    rw [hValue (V[(e,1)]) _ (prescribed_readout_axis (Q s (V[(e,1)])) k a).property]
    simpa [k,prescribed_readout_axis,add_sub_assoc] using h
  · obtain ⟨p,hp,h⟩ := hGerm root
    refine ⟨p,hInterior s root ▸ hp,h.mono fun y ⟨hy,hEq⟩ => ?_⟩
    exact (hValue root y hy).trans hEq

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
