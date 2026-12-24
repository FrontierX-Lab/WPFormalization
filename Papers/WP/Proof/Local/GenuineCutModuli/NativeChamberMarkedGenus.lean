import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberFunnelRetraction
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

/-! The genus of the literal intrinsic chamber is invariant under an
actual oriented marking of its whole native funnel cover. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Topology

variable (Δ Λ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (F : Finset (Classes.Primitive Δ)) (J : Finset (Classes.Primitive Λ))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (hf' : OrbitSurface.area Λ univ ≠ ⊤)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (hs' : ∀ c ∈ J, InjOn (OrbitSurface.projection Λ ∘ (Classes.representative Λ c).axis)
    (Ico 0 (Classes.length Λ c)))
  (hd' : ∀ c ∈ J, ∀ d ∈ J, c ≠ d → Disjoint (Classes.trace Λ c) (Classes.trace Λ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (w : ℍ) (hw : w ∈ cutOpen Λ J)

local notation "D" => pieceGroup Δ F z
local notation "E" => pieceGroup Λ J w
local notation "C" => pieceDomain Δ F z
local notation "T" => pieceDomain Λ J w
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "R" => finiteCutQuotientSurface Λ hf' J hs' hd' w hw

/-- The actual closed chamber inclusion into its complete native cover
is a homotopy equivalence, keeping the exact piece and its outward ends. -/
def nativeChamberToCompleteHomotopyEquiv : ContinuousMap.HomotopyEquiv (Q).Point (OrbitSurface D) := by
  let : Finite (ConnectedComponents (boundary D C)) := finite_cut_boundary_components Δ F hs hd z hz
  let : ∀ i : ConnectedComponents (boundary D C),
      TopologicalSpace (actualTargetEndCircle Δ F hs hd z hz (Sum.inl i)) := fun i => instTopologicalSpaceActualTargetEndCircle Δ F hs hd z hz (Sum.inl i)
  exact (nativeChamberOutwardFunnelCylinders Δ F hs hd z hz).coreHomotopyEquiv
    (imageDomain_closed D C (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z))

/-- An actual equivariant homeomorphism of the original entire upstairs
plane transports the intrinsic original chamber Euler characteristic for
any equivariantly matched pair of genuine component stabilizers. -/
theorem native_chamber_euler_eq_of_full_piece_marking
    (G : ℍ ≃ₜ ℍ) (M : D ≃* E)
    (hAct : ∀ (a : D) (x : ℍ), G ((a : SL(2,ℝ)) • x) = (M a : SL(2,ℝ)) • G x) :
    finiteCutBettiEuler Δ hf F hs hd z hz = finiteCutBettiEuler Λ hf' J hs' hd' w hw := by
  let X := nativeChamberToCompleteHomotopyEquiv Δ F hf hs hd z hz
  let Y := nativeChamberToCompleteHomotopyEquiv Λ J hf' hs' hd' w hw
  let H := originalSLOrbitHomeomorph D E G M hAct
  let B : ContinuousMap.HomotopyEquiv (Q).Point (R).Point := X.trans (H.toHomotopyEquiv.trans Y.symm)
  rw [OriginalBD.oldChi_eq_threeBetti,OriginalBD.oldChi_eq_threeBetti,
    RationalHomology.finrank_eq_of_homotopyEquiv B 0,
    RationalHomology.finrank_eq_of_homotopyEquiv B 1,
    RationalHomology.finrank_eq_of_homotopyEquiv B 2]

/-- From the exact cusp-and-cuff count, the marked complete native covers
already identify the genuine geometric genus appearing in the descriptor. -/
theorem native_chamber_genus_eq_of_full_piece_marking
    (G : ℍ ≃ₜ ℍ) (M : D ≃* E)
    (hAct : ∀ (a : D) (x : ℍ), G ((a : SL(2,ℝ)) • x) = (M a : SL(2,ℝ)) • G x)
    (hCount : Nat.card (ParabolicCuspClass D) + Nat.card (ConnectedComponents (boundary D C)) =
      Nat.card (ParabolicCuspClass E) + Nat.card (ConnectedComponents (boundary E T))) :
    OriginalBD.geometricGenus Δ F z hz hf hs hd = OriginalBD.geometricGenus Λ J w hw hf' hs' hd' := by
  have he := native_chamber_euler_eq_of_full_piece_marking Δ Λ F J hf hf' hs hd hs' hd' z hz w hw G M hAct
  rw [OriginalBD.geometricGenus_euler,OriginalBD.geometricGenus_euler] at he
  omega

end WP.V5.Local.MarkedReference
