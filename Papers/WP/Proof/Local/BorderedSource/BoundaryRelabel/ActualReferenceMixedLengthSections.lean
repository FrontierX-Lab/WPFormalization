import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualOriginalMixedLengthDeformation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMixedPantsCofiniteFineCut
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorelFNFromPhysicalAnchors
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReferenceMixedSlice
import Papers.WP.Proof.Local.DisjointCarriers.ActualOriginalCutPantsCompletion
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.PeripheralCatalogue

/-! Actual original mixed marked length sections on every stable fixed
boundary vector, using the literal cuff words of the input pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.Statements
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking
open WP.V5.GenuineChildCut WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
open WP.V5.Stage1.NativePantsCatalogue

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ}

set_option maxHeartbeats 2500000 in
-- The full cut retains the input's exact chamber and all its physical words.
/-- Starting at the given actual mixed marking, the original whole cuff
tuple has arbitrary positive target lengths and a continuous local section. -/
theorem exists_actual_reference_mixed_length_section_at_rep
    (D : ReferencePants R P g) (ρ₀ : BorderedWP.MarkedRepresentation P L) :
    ∃ s : PositiveInternalCuffLengths g n,
      (∀ i, physicalLength (ρ₀.val.hom (D.axis i).deck) = s.val i) ∧
      (∀ t : PositiveInternalCuffLengths g n, ∃ ρ : BorderedWP.MarkedRepresentation P L,
        ∀ i, physicalLength (ρ.val.hom (D.axis i).deck) = t.val i) ∧
      ∃ (V : Set (PositiveInternalCuffLengths g n)) (hs : s ∈ V), IsOpen V ∧
        ∃ f : V → BorderedWP.MarkedRepresentation P L,
          Continuous (fun t => BorderedWP.toMarkedClass (f t)) ∧ (f ⟨s, hs⟩).val = ρ₀.val ∧
          ∀ t i, physicalLength ((f t).val.hom (D.axis i).deck) = t.val.val i := by
  classical
  let d := pantsDimension g n
  by_cases hd : d = 0
  · have hEmpty (i : Fin d) : False := Fin.elim0 (Fin.cast hd i)
    let s : PositiveInternalCuffLengths g n := ⟨fun _ => 1, fun _ => one_pos⟩
    exact ⟨s, fun i => (hEmpty i).elim, fun _ => ⟨ρ₀, fun i => (hEmpty i).elim⟩,
      univ, mem_univ _, isOpen_univ, fun _ => ρ₀, continuous_const, rfl,
      fun _ i => (hEmpty i).elim⟩
  obtain ⟨Γ, l, hDisc, hFree, m, p, κ, _, hS, hD, _, β, z, hz, hGrp⟩ :=
    actual_original_mixed_has_exact_cofinite_double_chamber P ρ₀
  let _ := hDisc
  let _ := hFree
  obtain ⟨Q⟩ := exists_peripheralSystem_of_cusp_equiv Γ.val l p β
  obtain ⟨A, c, B, _, hGroup, hCut, hB⟩ :=
    actual_original_mixed_pants_has_cofinite_fine_cut D ρ₀ Γ l κ hS hD z hz hGrp
  let a := Fin.append A B
  let _ : Nonempty (Fin (m + d)) := ⟨Fin.natAdd m ⟨0, Nat.pos_of_ne_zero hd⟩⟩
  obtain ⟨r, b, hb, j, hKeep, hPants⟩ := exists_actual_original_pants_completion Γ l Q a hCut
  let jL (i : Fin m) : Fin r := j (Fin.castAdd d i)
  let jI (i : Fin d) : Fin r := j (Fin.natAdd m i)
  have hInjL : Injective jL := j.injective.comp (Fin.castAdd_injective m d)
  have hInjI : Injective jI := j.injective.comp (Fin.natAdd_injective d m)
  have hLeft (i : Fin m) : b (jL i) = A i :=
    (congrFun hKeep (Fin.castAdd d i)).trans (Fin.append_left _ _ _)
  have hRight (i : Fin d) : b (jI i) = B i :=
    (congrFun hKeep (Fin.natAdd m i)).trans (Fin.append_right _ _ _)
  have hApart (i : Fin m) : jL i ∉ range jI := by
    rintro ⟨v, hv⟩
    have he := congrArg Fin.val (j.injective hv)
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he
    omega
  let xFun (t : PositiveInternalCuffLengths g n) (i : Fin r) : ℝ :=
    Function.extend jI t.val (fun q => (b q).period) i
  have hIn (t : PositiveInternalCuffLengths g n) (i : Fin d) : xFun t (jI i) = t.val i :=
    hInjI.extend_apply t.val _ i
  have hOut (t : PositiveInternalCuffLengths g n) (i : Fin r) (hi : i ∉ range jI) :
      xFun t i = (b i).period := Function.extend_apply' t.val _ i hi
  let x (t : PositiveInternalCuffLengths g n) : PositiveLengths r := ⟨xFun t, by
    intro i
    by_cases hi : i ∈ range jI
    · obtain ⟨v, rfl⟩ := hi
      rw [hIn]
      exact t.property v
    · rw [hOut t i hi]
      exact (b i).period_pos⟩
  have hx : Continuous x := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    by_cases hi : i ∈ range jI
    · obtain ⟨v, rfl⟩ := hi
      exact ((continuous_apply v).comp continuous_subtype_val).congr (fun t => (hIn t v).symm)
    · exact continuous_const.congr (fun t => (hOut t i hi).symm)
  let s : PositiveInternalCuffLengths g n := ⟨fun i => (B i).period, fun i => (B i).period_pos⟩
  have hBase (i : Fin r) : (x s).val i = (b i).period := by
    by_cases hi : i ∈ range jI
    · obtain ⟨v, rfl⟩ := hi
      exact (hIn s v).trans (congrArg PSLAxis.period (hRight v)).symm
    · exact hOut s i hi
  have hFixed (t : PositiveInternalCuffLengths g n) (i : Fin m) :
      (x t).val (jL i) = (x s).val (jL i) :=
    (hOut t (jL i) (hApart i)).trans (hOut s (jL i) (hApart i)).symm
  obtain ⟨E, _, _, hE⟩ := original_cut_chambers_of_equal_traces Γ.val A (b ∘ jL)
    (fun i => congrArg (pslAxisTrace Γ.val) (hLeft i).symm)
  have hRetained : ρ₀.val.hom.range = Deck (componentSurface Γ.val (b ∘ jL) (E c)) :=
    hGroup.symm.trans (hE c).symm
  have hWord (i : Fin d) : ((b (jI i)).deck : PSL2) = ρ₀.val.hom (D.axis i).deck := by
    rw [hRight]
    exact (hB i).2.1
  let _ : PreconnectedSpace (PositiveInternalCuffLengths g n) :=
    positiveLengths_preconnected_space d
  obtain ⟨hGlobal, V, hs, hV, f, hf, hOrigin, hRead⟩ :=
    exists_original_mixed_length_deformation_through Γ l Q b hb s x hx hBase
      (fun v => Or.inl (hPants v)) jL hInjL hFixed (E c) ρ₀ hRetained jI (fun i => (D.axis i).deck)
      hWord
  refine ⟨s, fun i => (hB i).2.2.symm, ?_, V, hs, hV, f, hf, hOrigin, ?_⟩
  · intro t
    obtain ⟨ρ, hρ⟩ := hGlobal t
    exact ⟨ρ, fun i => (hρ i).trans (hIn t i)⟩
  · intro t i
    exact (hRead t i).trans (hIn t.val i)

/-- On the literal original marked quotient, each positive internal
length vector has an open continuous length section. -/
theorem actual_reference_mixed_length_sections
    (D : ReferencePants R P g) (hL : ∀ i, 0 ≤ L i) (ell : PositiveInternalCuffLengths g n) :
    ∃ U : Set (PositiveInternalCuffLengths g n), IsOpen U ∧ ell ∈ U ∧
      ∃ f : U → BorderedWP.MarkedClass P L, Continuous f ∧
        ∀ t : U, ∀ ρ : BorderedWP.MarkedRepresentation P L,
          BorderedWP.toMarkedClass ρ = f t →
          ∀ i, physicalLength (ρ.val.hom (D.axis i).deck) = t.val.val i := by
  obtain ⟨ρ₀⟩ := exists_actual_reference_mixed_slice R P D L hL
  obtain ⟨_, _, hGlobal, _⟩ := exists_actual_reference_mixed_length_section_at_rep D ρ₀
  obtain ⟨ρ₁, hEll⟩ := hGlobal ell
  obtain ⟨s, hS, _, U, hs, hU, f, hf, _, hRead⟩ :=
    exists_actual_reference_mixed_length_section_at_rep D ρ₁
  have hCenter : s = ell := Subtype.ext (funext fun i => (hS i).symm.trans (hEll i))
  refine ⟨U, hU, hCenter ▸ hs, fun t => BorderedWP.toMarkedClass (f t), hf, ?_⟩
  intro t ρ hEq i
  let read : BorderedWP.MarkedClass P L → ℝ :=
    Quot.lift (fun u : BorderedWP.MarkedRepresentation P L =>
      physicalLength (u.val.hom (D.axis i).deck)) (by
        rintro u v ⟨q, hq⟩
        rw [hq]
        simpa only [inv_inv] using
          (physicalLength_conjugate (u.val.hom (D.axis i).deck) q⁻¹).symm)
  exact (congrArg read hEq).trans (hRead t i)

end WP.V5.BoundaryRelabelProposal
