import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberClosedLiftRetwist
import Papers.WP.Proof.Topology.ActualMarkedCoreLoopDeck

/-! The physical angular generator of the original closed chamber is
the same primitive word up to the native signed conjugacy. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps PhysicalCuspLabels
open WP.V5.BoundaryRelabelProposal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ) (hz : z ∈ cutOpen Γ F)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ e ∈ F, c ≠ e → Disjoint (Classes.trace Γ c) (Classes.trace Γ e))

local notation "D" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z

/-- The exact physical period of a given actual lift is the original
primitive length of that lift's own original class. -/
theorem native_named_physical_period (i : BoundaryCutLift Γ F z) :
    physicalPeriod Γ F hs hd z hz (boundaryCutLiftComponent Γ F z i) =
      Classes.length Γ i.val.1.val := by
  have h := catalog_signature Γ F hs hd z hz i
  exact congrArg (fun p : F × Bool => Classes.length Γ p.1.val) h

/-- An exact signed translation by a full period on a literal named
side is the actual boundary primitive up to a signed chamber conjugacy. -/
theorem native_named_physical_primitive_signed
    (i : BoundaryCutLift Γ F z) (u : ℝ → ℍ) (hu : Isometry u)
    (hRange : range u = range (fun t => (namedPantsPhysicalAxis Γ F z i t).val))
    (a : D) (s : ℤ) (hSign : s = 1 ∨ s = -1)
    (hStep : ∀ t, a ^ s • u t = u (t + Classes.length Γ i.val.1.val)) :
    let b := markedEndDeck Γ F hs hd z hz (.inl (boundaryCutLiftComponent Γ F z i))
    ∃ δ : D, a = δ * b * δ⁻¹ ∨ a = δ * b⁻¹ * δ⁻¹ := by
  intro b
  let k := boundaryCutLiftComponent Γ F z i
  let L := Classes.length Γ i.val.1.val
  let v (t : ℝ) := (namedPantsPhysicalAxis Γ F z i t).val
  let w (t : ℝ) := (retainedPantsPhysicalAxis Γ F z hz hs hd k t).val
  let P := markedBoundaryPrimitiveAxis Γ F hs hd z hz k
  have hP : P.period = L := native_named_physical_period Γ F z hz hs hd i
  have hv : Isometry v := namedPantsPhysicalAxis_isometry Γ F z i
  obtain ⟨ε,hε,hTranslate⟩ := coincident_axes_transport_translation u v hu hv hRange
  have hShift : ∀ t, a ^ s • v t = v (t + ε * L) :=
    hTranslate (fun x => a ^ s • x) L hStep
  obtain ⟨δ,hδ⟩ := named_pants_axis_eq_deck_canonical Γ F z hz hs hd i
  have hV (t : ℝ) : v t = δ • w t := (hδ t).symm
  have hW (t : ℝ) : b • w t = w (t + L) := by
    have he := deckEquiv_apply D ((deckEquiv D).symm P.deck) (P.axis t)
    rw [(deckEquiv D).apply_symm_apply] at he
    have h := he.symm.trans (P.translates t)
    rwa [hP] at h
  have hInv (t : ℝ) : b⁻¹ • w t = w (t + -L) := by
    apply IsCancelSMul.left_cancel b
    rw [smul_inv_smul,hW]
    congr 1
    ring
  cases hε with
  | inl h =>
    have hWord : a ^ s = δ * b * δ⁻¹ := by
      apply IsCancelSMul.right_cancel _ _ (v 0)
      rw [hShift,h,one_mul,hV,hV,mul_smul,mul_smul,inv_smul_smul,hW]
    rcases hSign with h | h
    · exact ⟨δ,Or.inl (by simpa only [h,zpow_one] using hWord)⟩
    · rw [h,zpow_neg_one] at hWord
      refine ⟨δ,Or.inr ?_⟩
      rw [← inv_inv a,hWord]
      group
  | inr h =>
    have hWord : a ^ s = δ * b⁻¹ * δ⁻¹ := by
      apply IsCancelSMul.right_cancel _ _ (v 0)
      rw [hShift,h,neg_one_mul,hV,hV,mul_smul,mul_smul,inv_smul_smul,hInv]
    rcases hSign with h | h
    · exact ⟨δ,Or.inr (by simpa only [h,zpow_one] using hWord)⟩
    · rw [h,zpow_neg_one] at hWord
      refine ⟨δ,Or.inl ?_⟩
      rw [← inv_inv a,hWord]
      group

end WP.V5.Local.MarkedReference
