import Papers.WP.Proof.Local.DisjointCarriers.ActualSeamHolonomy
import Papers.WP.Proof.Local.WeilPetersson.FrickeCoreCalibrationTargets
import Papers.WP.Proof.Local.CyclicTupleUnfolding.PrimitiveGroup
import Papers.WP.Proof.Local.FixedTuple.Conjugation
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

/-! The labelled peripheral axes of each actual prescribed child have their
own primitive stabilizers, including the two indices on a self-paired cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.Representation
open WP.V5.Local.RootClosed WP.V5.Local.CutTree WP.V5.Stage1.CyclicUnfold
open WP.V5.Spectral.QuotientConjugacyProof
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicBoundary

private theorem commute_preserving_axis (Γ : SurfaceGroup) (P : SL(2, ℝ)) (a b : Deck Γ)
    (ha : ∀ t, (a : PSL2) • conjugateAxis P t ∈ range (conjugateAxis P))
    (hb : ∀ t, (b : PSL2) • conjugateAxis P t ∈ range (conjugateAxis P)) :
    Commute a b := by
  obtain ⟨A,hA₀,hA₁,hA⟩ := deck_preserving_line_frame Γ P a ha
  obtain ⟨B,hB₀,hB₁,hB⟩ := deck_preserving_line_frame Γ P b hb
  let r := Real.log (A 0 0 ^ 2)
  let s := Real.log (B 0 0 ^ 2)
  have hA' (t : ℝ) : (a : PSL2) • conjugateAxis P t = conjugateAxis P (t+r) := by
    rw [hA]
    simp only [conjugateAxis,inv_smul_smul,smul_axis_of_offDiagonal_zero A hA₀ hA₁,r]
  have hB' (t : ℝ) : (b : PSL2) • conjugateAxis P t = conjugateAxis P (t+s) := by
    rw [hB]
    simp only [conjugateAxis,inv_smul_smul,smul_axis_of_offDiagonal_zero B hB₀ hB₁,s]
  let := UniformPrimitiveProof.free_psl_of_discrete_torsionFree Γ.val.group Γ.property.2
  change a*b = b*a
  apply IsCancelSMul.right_cancel _ _ (conjugateAxis P 0)
  change ((a : PSL2)*(b : PSL2)) • conjugateAxis P 0 =
    ((b : PSL2)*(a : PSL2)) • conjugateAxis P 0
  simp only [mul_smul,hA',hB',zero_add,add_comm]

private theorem axial_deck_preserves_range (a : PSL2) (P : SL(2, ℝ))
    (hax : IsAxial a) (hP : axisSet a = range (conjugateAxis P)) :
    ∀ t, a • conjugateAxis P t ∈ range (conjugateAxis P) := by
  obtain ⟨c,hc,L,hL,htr⟩ := hax
  have hRange : range c = range (conjugateAxis P) :=
    (axisSet_eq_range a c hc L hL htr).symm.trans hP
  intro t
  obtain ⟨u,hu⟩ := hRange.symm ▸ mem_range_self t
  rw [← hu,htr,← hRange]
  exact mem_range_self _

variable {Q : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem Q.val n}
  {L : Fin n → ℝ} (ρ : BorderedWP.MarkedRepresentation P L)

local notation "Γ" => BorderedWP.markedImage ρ

def labelledBoundaryDeck (i : Fin n) : Deck Γ :=
  ⟨ρ.val.hom (P.generator i),P.generator i,rfl⟩

private theorem labelledBoundaryDeck_primitive (i : Fin n) : NativePrimitive Γ (labelledBoundaryDeck ρ i) := by
  have h := P.primitive i
  refine ⟨?_,?_⟩
  · intro he
    apply h.1
    apply ρ.property.faithful
    exact (congrArg Subtype.val he).trans (map_one ρ.val.hom).symm
  · intro b m hm he
    obtain ⟨d,hd⟩ := b.property
    apply h.2 d m hm
    apply ρ.property.faithful
    rw [map_pow,hd]
    exact congrArg Subtype.val he

/-- A child deck transformation can identify two whole marked positive
boundary axes precisely when they have the same formal label and the
transformation belongs to that label's own primitive cyclic group. -/
theorem actual_labelled_boundary_translate_eq_iff (i j : Fin n)
    (hi : 0 < L i) (hj : 0 < L j) (g : Deck Γ) :
    ((fun z : ℍ => (g : PSL2) • z) '' axisSet (ρ.val.hom (P.generator i)) =
      axisSet (ρ.val.hom (P.generator j))) ↔
      i = j ∧ g ∈ Subgroup.zpowers (labelledBoundaryDeck ρ i) := by
  let a := labelledBoundaryDeck ρ i
  let b := labelledBoundaryDeck ρ j
  have hAxA : IsAxial (a : PSL2) := ρ.property.boundary_axial i hi
  have hAxB : IsAxial (b : PSL2) := ρ.property.boundary_axial j hj
  have hPrimA := labelledBoundaryDeck_primitive ρ i
  have hPrimB := labelledBoundaryDeck_primitive ρ j
  change ((fun z : ℍ => (g : PSL2) • z) '' axisSet (a : PSL2) = axisSet (b : PSL2)) ↔
    i = j ∧ g ∈ Subgroup.zpowers a
  constructor
  · intro h
    let d := g*a*g⁻¹
    have hD : axisSet (d : PSL2) = axisSet (b : PSL2) := by
      change axisSet ((g : PSL2)*(a : PSL2)*(g : PSL2)⁻¹) = _
      rwa [conjugate_axisSet]
    obtain ⟨c,hc,M,hM,htr⟩ := ρ.property.boundary_axial j hj
    obtain ⟨Q',hQ',_⟩ := actual_axis_frame (b : PSL2) c hc M hM htr
    have hB : axisSet (b : PSL2) = range (conjugateAxis Q') := by
      exact (axisSet_eq_range (b : PSL2) c hc M hM htr).trans
        (congrArg Set.range (show c = conjugateAxis Q' from funext hQ'))
    have hdLine (t : ℝ) : (d : PSL2) • conjugateAxis Q' t ∈ range (conjugateAxis Q') := by
      rw [← hB,← hD]
      obtain ⟨x,hx,hxEq⟩ := h.symm ▸ (hB.symm ▸ mem_range_self t)
      have hAxIn : (a : PSL2) • x ∈ axisSet (a : PSL2) := by
        obtain ⟨c,hc,L,hL,hh⟩ := hAxA
        rw [axisSet_eq_range _ c hc L hL hh] at hx ⊢
        obtain ⟨v,rfl⟩ := hx
        rw [hh]
        exact mem_range_self _
      rw [← hxEq]
      change ((g : PSL2)*(a : PSL2)*(g : PSL2)⁻¹) • ((g : PSL2) • x) ∈ axisSet (d : PSL2)
      rw [mul_smul,mul_smul,inv_smul_smul]
      exact hD.symm ▸ (h ▸ mem_image_of_mem _ hAxIn)
    have hComm := commute_preserving_axis Γ Q' b d
      (axial_deck_preserves_range (b : PSL2) Q' hAxB hB) hdLine
    have hPow := primitive_centralizer_mem Γ b hPrimB d hComm
    have hdPrim : IsPrimitiveIn (Γ).val.group (d : PSL2) := by
      exact WP.V5.Local.FixedTuple.primitive_conjugate Γ g (a : PSL2)
        ((native_primitive_iff_psl Γ a).mp hPrimA)
    have hPow' : (d : PSL2) ∈ Subgroup.zpowers (b : PSL2) := by
      obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hPow
      exact Subgroup.mem_zpowers_iff.mpr ⟨k,congrArg Subtype.val hk⟩
    have hSame : i = j := by
      by_contra hij
      apply WP.V5.SignedWPPointGap.peripheral_images_distinct P L ρ i j hij
      rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse (Γ).val.group b.property hdPrim hPow'
        with he | he
      · exact ⟨g,Or.inl he.symm⟩
      · refine ⟨g,Or.inr ?_⟩
        calc
          (b : PSL2) = ((d : PSL2)⁻¹) := by rw [he,inv_inv]
          _ = (g : PSL2)*(a : PSL2)⁻¹*(g : PSL2)⁻¹ := by change (g.val*a.val*g.val⁻¹)⁻¹ = _; group
    subst j
    have hgLine (t : ℝ) : (g : PSL2) • conjugateAxis Q' t ∈ range (conjugateAxis Q') := by
      rw [← hB]
      exact h ▸ mem_image_of_mem _ (hB.symm ▸ mem_range_self t)
    exact ⟨rfl, primitive_centralizer_mem Γ a hPrimA g
      (commute_preserving_axis Γ Q' a g (axial_deck_preserves_range (a : PSL2) Q' hAxA hB) hgLine)⟩
  · rintro ⟨rfl,hg⟩
    obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hComm : Commute (a : PSL2) (g : PSL2) := by
      rw [← congrArg (fun z : Deck Γ => (z : PSL2)) hk]
      exact (Commute.refl (a : PSL2)).zpow_right k
    rw [← conjugate_axisSet,← hComm.eq,mul_assoc,mul_inv_cancel,mul_one]

end WP.V5.Stage1.DisjointCarriers
