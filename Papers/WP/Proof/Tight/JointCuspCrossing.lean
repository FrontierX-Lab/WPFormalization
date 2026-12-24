import Papers.WP.Proof.Tight.JointCuspAlternation
import Papers.WP.Proof.Tight.JointCuspTwist

/-! Finiteness of a prescribed length fibre for an arbitrary axial word
crossing a separating cuff. Neither side of the cuff is required to be
a pair of pants, and the alternating word may have any positive length. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCrossing

open Set Function
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Stage1.CoherentLift
open WP.V5.RootedHolonomy.PositiveFrame
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicThin (commute_diagonal_matrices)
open WP.V5.BoundaryRelabelProposal CuspAlternation WP.V5.Local.CoreMarking WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

open private native_axis_projective_wall_stabilizer
  from Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalSideNoncommute

section Topology

variable {Γ : SurfaceGroup} (a : PSLAxis Γ) (E : CutSides a)

local notation "L₁" => componentStabilizer a E.left
local notation "R₁" => componentStabilizer a E.right

lemma sides_generate (h : SeparatingPresentation.{0} E) : L₁ ⊔ R₁ = ⊤ := by
  let K := (L₁) ⊔ (R₁)
  let f : (L₁) →* K := Subgroup.inclusion le_sup_left
  let q : (R₁) →* K := Subgroup.inclusion le_sup_right
  obtain ⟨φ, hφ, _⟩ := h.2 K f q (fun _ => rfl)
  have he := h.2 (Deck Γ) (L₁).subtype (R₁).subtype (fun _ => rfl)
  have hs : K.subtype.comp φ = MonoidHom.id _ := he.unique
    ⟨fun u => congrArg Subtype.val (hφ.1 u), fun v => congrArg Subtype.val (hφ.2 v)⟩
    ⟨fun _ => rfl, fun _ => rfl⟩
  apply top_unique
  intro b _
  have hb : (φ b).val = b := DFunLike.congr_fun hs b
  exact hb ▸ (φ b).property

include E in
lemma edge_of_commute (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (b : Deck Γ) (hb : Commute a.deck b) :
    b ∈ wallStabilizer a := by
  let u := nativePrimitiveAxis Γ l a
  have hs : range u.axis = axisWall a := rfl
  obtain ⟨y, rfl⟩ := l.equivalence.surjective b
  have hy : y ∈ Subgroup.zpowers ((deckEquiv l.group).symm u.deck) := by
    by_contra hn
    exact original_physical_axis_not_commute_of_native_noncuff_power Γ l a E u hs y hn hb
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  rw [map_zpow]
  exact (wallStabilizer a).zpow_mem (native_axis_projective_wall_stabilizer Γ l a u hs) m

def Crosses (b : Deck Γ) := ¬ Stays (L₁) (R₁) b

include E in
lemma noncommuting (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (h : SeparatingPresentation.{0} E)
    (b : Deck Γ) (hb : Crosses a E b) :
    ∃ w : List ((L₁) × (R₁)), w ≠ [] ∧ related b (word (L₁) (R₁) w) ∧
      ∀ p ∈ w, ¬ Commute a.deck p.1.val ∧ ¬ Commute a.deck p.2.val := by
  obtain ⟨w, hw, hr, hp⟩ := reduced (L₁) (R₁) (sides_generate a E h) hb
  refine ⟨w, hw, hr, ?_⟩
  intro p hq
  exact ⟨fun hc => (hp p hq).1 (E.edgeRight (edge_of_commute a E l _ hc)),
    fun hc => (hp p hq).2 (E.edgeLeft (edge_of_commute a E l _ hc))⟩

end Topology

set_option maxHeartbeats 2400000 in
-- The physical and framed side actions are compared on the entire alternating list.
theorem finite
    {R : CofiniteSurfaceGroup} {n : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (A : PSLAxis R.val) (E : CutSides A)
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tau : ℝ → Representation R)
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho.val A.deck P)
    (hTw : ∀ t, ∃ F, SeparatingTwistRelation E rho.val (tau t) F t)
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hS : SeparatingPresentation.{0} E) (b : Deck R.val) (hB : Crosses A E b)
    (hAxial : ∀ t, IsAxial ((tau t).hom b)) (d : ℝ) :
    Set.Finite {t : ℝ | physicalLength ((tau t).hom b) = d} := by
  let a := A.deck
  let ℓ := physicalLength (rho.val.hom a)
  let Γ := rho.val.hom.range
  let : DiscreteTopology Γ := rho.property.discrete
  let L₀ := classicalLift Γ rho.property.torsionFree
  let : DiscreteTopology L₀.group := lift_discrete Γ L₀
  let G := conjugatedGroup L₀.group P
  let : DiscreteTopology G := conjugatedGroup_discrete L₀.group P
  let R₀ (c : Deck R.val) : Γ := ⟨rho.val.hom c,⟨c,rfl⟩⟩
  let s (c : Deck R.val) : L₀.group := L₀.equivalence.symm (R₀ c)
  let M (c : Deck R.val) : SL(2, ℝ) := P⁻¹ * (s c : SL(2, ℝ)) * P
  have hMFrame (c) : P * M c * P⁻¹ = (s c : SL(2, ℝ)) := by dsimp only [M]; group
  have hMem (c) : M c ∈ G := by
    exact (mem_conjugatedGroup _ _ _).mpr ((hMFrame c).symm ▸ (s c).property)
  have hProj (c) : projectInFrame P (M c) = rho.val.hom c := by
    change project (P*M c*P⁻¹) = _
    rw [hMFrame]
    change (QuotientGroup.mk (s c : SL(2, ℝ)) : PSL2) = _
    rw [L₀.projects]
    change (L₀.equivalence (L₀.equivalence.symm (R₀ c)) : PSL2) = _
    rw [L₀.equivalence.apply_symm_apply]
  have hDiag (t) : projectInFrame P (diagonal t) = physicalAxisTranslation P t := rfl
  have hSame : project (diagonal ℓ) = project (M a) := by
    apply (MulAut.conj (project P)).injective
    rw [← projectInFrame_eq,← projectInFrame_eq,hDiag,hProj]
    exact hP.2.symm
  have hSL : diagonal ℓ ∈ G ∨ -diagonal ℓ ∈ G := by
    rcases sl_mk_eq_sign (diagonal ℓ) (M a) hSame with he | he
    · exact Or.inl (he.symm ▸ hMem a)
    · have he' : -diagonal ℓ = M a := by rw [he,neg_neg]
      exact Or.inr (he'.symm ▸ hMem a)
  have hOff (c : Deck R.val) (hc : ¬ Commute a c) : M c 1 0 ≠ 0 := by
    intro h10
    have h01 := (offDiagonal_zero_iff_of_signed_diagonal_mem G ℓ hP.1.ne' hSL (M c)
      (Or.inl (hMem c))).mpr h10
    have hDiagZeros : diagonal ℓ 0 1 = 0 ∧ diagonal ℓ 1 0 = 0 := by simp [diagonal_val]
    have hMat := commute_diagonal_matrices (diagonal ℓ) (M c) hDiagZeros ⟨h01,h10⟩
    have hPSL := hMat.map (projectInFrame P)
    rw [hDiag,hProj,← hP.2] at hPSL
    exact hc (rho.property.faithful (by simpa only [map_mul] using hPSL.eq))
  have hUpper (c : Deck R.val) (hc : ¬ Commute a c) : M c 0 1 ≠ 0 := fun h0 =>
    hOff c hc ((offDiagonal_zero_iff_of_signed_diagonal_mem G ℓ hP.1.ne' hSL (M c)
      (Or.inl (hMem c))).mp h0)
  let X₁ := componentStabilizer A E.left
  let X₂ := componentStabilizer A E.right
  let Φ (p : X₁ × X₂) : CuspTwist.Pair := (M p.1.val, M p.2.val)
  obtain ⟨w, hw, ⟨q, hq⟩, hp⟩ := noncommuting A E l hS b hB
  have hCross : CuspTwist.Crosses (w.map Φ) := by
    intro p h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact mul_ne_zero (hUpper _ (hp u hu).1) (hOff _ (hp u hu).2)
  have hWord (t : ℝ) (v : List (X₁ × X₂)) :
      projectInFrame P (CuspTwist.holonomy (v.map Φ) t) = (tau t).hom (word X₁ X₂ v) := by
    induction v with
    | nil => simp [CuspTwist.holonomy, word]
    | cons p v ih =>
      have hPair : projectInFrame P (CuspTwist.factor t (Φ p)) =
          (tau t).hom (pair X₁ X₂ p) := by
        obtain ⟨F, hSides⟩ := hTw t
        have hT := actual_twist_translation_eq_of_normalizations F P ℓ hP.1
          (hSides.1.2.symm.trans hP.2) t
        have hY := hSides.2.1 p.1
        have hZ := hSides.2.2 p.2
        change (tau t).hom p.1.val = _ at hY
        change (tau t).hom p.2.val = _ at hZ
        rw [pair, map_mul (tau t).hom, hY, hZ, hT]
        simp only [CuspTwist.factor, Φ, map_mul, map_inv, hProj, hDiag]
        group
      change projectInFrame P
        (CuspTwist.factor t (Φ p) * CuspTwist.holonomy (v.map Φ) t) = _
      rw [map_mul, hPair, ih, cons, map_mul]
  let W := CuspTwist.holonomy (w.map Φ)
  have hRel (t) : projectInFrame P (W t) =
      (tau t).hom q * (tau t).hom b * ((tau t).hom q)⁻¹ := by
    rw [show projectInFrame P (W t) = _ from hWord t w, hq, map_mul, map_mul, map_inv]
  have hHyp (t) : 2 < |Matrix.trace (W t).val| := by
    have hAx : IsAxial (projectInFrame P (W t)) := by
      rw [hRel]
      exact WP.V5.Local.CuspLabels.isAxial_conjugate (hAxial t) _
    change IsAxial (project (P * W t * P⁻¹)) at hAx
    have hTrace := (isAxial_mk_iff (P * W t * P⁻¹)).mp hAx
    rwa [trace_conjugate] at hTrace
  have hLen (t) : translationLength (W t) = physicalLength ((tau t).hom b) := by
    rw [← translationLength_conjugate (W t) P]
    change physicalLength (projectInFrame P (W t)) = _
    rw [hRel, physicalLength_conjugate]
  apply (CuspTwist.length_finite _ (by simpa using hw) hCross hHyp d).subset
  intro t ht
  exact (hLen t).trans ht

end WP.V5.GenuineChildCut.CuspCrossing
end
