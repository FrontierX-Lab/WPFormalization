import Papers.WP.Proof.Local.GenuineCutModuli.OriginalClosedChamberRelativeMarking
import Papers.WP.Proof.Local.MarkedReference.ActualEndDeckTransport
import Papers.WP.Proof.Local.MarkedReference.ActualTargetEndLabels
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer

/-! The completed original chamber comparison can be chosen to realize the
actual labelled peripheral systems and its exact based deck equivalence. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.CoreMarking WP.V5.Local.CoreEnds WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.V5.Spectral.ActualCuspCountProof
open WP.Topology WP.Topology.StandardOrientable

variable (R : CofiniteSurfaceGroup) (r : SL2Lift (Deck R.val))
  [DiscreteTopology r.group] [IsCancelSMul r.group ℍ]
  (hr : OrbitSurface.area r.group univ ≠ ⊤) (d : ℝ) (hd : 0 < d) (hdF : d < fillCut)
  (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd₀ : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F) (hf : OrbitSurface.area Δ univ ≠ ⊤)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  (hD : pieceGroup Δ F z = l.group)
  (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
  {a k : ℕ} (P : PeripheralSystem R.val (a+k))
  (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)

local notation "G" => r.group
local notation "D" => pieceGroup Δ F z
local notation "K₀" => deepParabolicTruncation G d
local notation "M₀" => coreBoundary G d
local notation "K" => finiteCutCompactCore Δ F z hz
local notation "M" => markedCoreBoundary Δ F hs hd₀ z hz hf
local notation "S" => actualClosedCuspCylinders G d hd (hdF.trans_le fillCut_small)
local notation "T" => actualTargetClosedCylinderEnds Δ F hs hd₀ z hz
local notation "Eₗ" => actualTargetEndLabels Δ F z Γ l hD hC Q B
local notation "Eₛ" => peripheralCuspClassEquiv R.val r P
local notation "π" => OrbitSurface.projection G
local notation "ρ" => OrbitSurface.projection D

private theorem matrix_conjugacy_gives_label
    {H : Subgroup SL(2,ℝ)} {L : SurfaceGroup} (e : H ≃* Deck L) {u v : H}
    (h : ∃ b : H, u = b * v * b⁻¹ ∨ u = b * v⁻¹ * b⁻¹) :
    pslConjugateOrInverse (e u) (e v) := by
  apply pslConjugateOrInverse_equivalence.symm
  obtain ⟨b,hb | hb⟩ := h
  · exact ⟨e b,Or.inl (by simpa only [map_mul,map_inv] using congrArg e hb)⟩
  · exact ⟨e b,Or.inr (by simpa only [map_mul,map_inv] using congrArg e hb)⟩

include hr in
/-- Choose the actual labelled marking on the completed native chamber so
the prescribed reference cusp and boundary words are retained, while the
same exact quotient map carries every closed cusp tail to its named end. -/
theorem exists_original_prescribed_completed_chamber_marking {g : ℕ}
    (P₀ : PairModel K₀ M₀ g (a+k)) (Q₀ : PairModel K M g (a+k))
    (hValid : 1 ≤ g ∨ 1 ≤ a+k) :
    ∃ (J : CoreMarking R Γ P Q B) (H : OrbitSurface G ≃ₜ OrbitSurface D) (E : G ≃* D),
      J.equivalence = r.equivalence.symm.trans (E.trans (coherentLiftOnEqualSubgroup l D hD).equivalence) ∧
      (∀ c, H '' (S).ends c = (T).ends (Eₗ ((Eₛ).symm c))) ∧
      (∀ x, ρ (J.plane x) = H (π x)) ∧
      ∀ (u : G) x, J.plane (u • x) = E u • J.plane x := by
  let β := (Eₛ).symm.trans Eₗ
  obtain ⟨H,L,E,_,_,_,hEnds,hL,_,_,_,hProj,hDeck⟩ :=
    exists_native_completed_oriented_reference_comparison G hr d hd hdF
      Δ F hs hd₀ z hz hf P₀ Q₀ hValid β
  let m := coherentLiftOnEqualSubgroup l D hD
  let e := r.equivalence.symm.trans (E.trans m.equivalence)
  have hLabel (j : Fin (a+k)) :
      pslConjugateOrInverse (e (P.generator j))
        (actualMarkedCoreEnd Δ F hs hd₀ z hz Γ l hD hC (Eₗ j)).generator := by
    let p := peripheralPrimitive R.val r P j
    let c := Eₛ j
    let q := cuspClassPrimitive G c
    have hCusp : Quotient.mk (parabolicCuspSetoid G) q =
        Quotient.mk (parabolicCuspSetoid G) p := Quotient.out_eq c
    have h1 : pslConjugateOrInverse ((E.trans m.equivalence) p.val)
        ((E.trans m.equivalence) q.val) :=
      matrix_conjugacy_gives_label (E.trans m.equivalence) ((parabolicCuspClass_eq_iff G q p).mp hCusp)
    have hβ : β c = Eₗ j := by
      change Eₗ ((Eₛ).symm (Eₛ j)) = Eₗ j
      rw [(Eₛ).symm_apply_apply]
    have h2 := lift_transports_actual_closed_end_generator G d hd
      (hdF.trans_le fillCut_small) c Δ F hs hd₀ z hz (Eₗ j) H L E hProj hDeck 0
      (fun p _ => by
        have hp := mem_image_of_mem H p.property
        rw [hEnds,hβ] at hp
        exact hp)
    have h3 : (actualMarkedCoreEnd Δ F hs hd₀ z hz Γ l hD hC (Eₗ j)).generator =
        m.equivalence (markedEndDeck Δ F hs hd₀ z hz (Eₗ j)) :=
      actualMarkedCoreEnd_generator Δ F hs hd₀ z hz Γ l hD hC (Eₗ j)
    rw [h3]
    exact pslConjugateOrInverse_equivalence.trans h1 (matrix_conjugacy_gives_label m.equivalence h2)
  have hLabels := actualTargetEndLabels_generators Δ F hs hd₀ z hz Γ l hD hC Q B
  let J : CoreMarking R Γ P Q B := {
    equivalence := e
    plane := L
    oriented := hL
    equivariant := fun u x => by
      let v := r.equivalence.symm u
      have hIn : (u : PSL2) • x = (v : SL(2,ℝ)) • x := by
        simpa only [v,MulEquiv.apply_symm_apply] using lift_action R.val r v x
      change L ((u : PSL2) • x) = (m.equivalence (E v) : PSL2) • L x
      rw [hIn,lift_action Γ m]
      exact hDeck v x
    cusp_labels := fun j => pslConjugateOrInverse_equivalence.trans (hLabel (Fin.castAdd k j)) (hLabels.1 j)
    boundary_labels := fun j => pslConjugateOrInverse_equivalence.trans (hLabel (Fin.natAdd a j)) (hLabels.2 j)}
  exact ⟨J,H,E,rfl,hEnds,hProj,hDeck⟩

end WP.V5.Local.MarkedReference
