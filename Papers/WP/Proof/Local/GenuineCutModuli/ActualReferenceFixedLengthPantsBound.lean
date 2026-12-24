import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferenceOrderedMixedPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRelabelling

/-! Every actual fixed length face has a real uniformly bounded pants
cut under the original marked reference, including mixed zero labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

private def original_reference_identity_marking
    {n : ℕ} (Q : CofiniteSurfaceGroup) (P : PeripheralSystem Q.val n) :
    FN.MarkedRepresentation P := by
  let ρ : Representation Q := ⟨(Deck Q.val).subtype⟩
  have hRange : ρ.hom.range = Deck Q.val := by
    ext z
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    · intro hz
      exact ⟨⟨z,hz⟩,rfl⟩
  let hd : DiscreteTopology ρ.hom.range := hRange.symm ▸ Q.val.property.1
  let ht : TorsionFree ρ.hom.range := hRange.symm ▸ Q.val.property.2
  have hImage : representationImage Q ρ hd ht = Q.val := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    exact congrArg SetLike.coe hRange
  refine ⟨ρ,⟨Subtype.val_injective,hd,ht,hImage.symm ▸ Q.property,?_,?_⟩⟩
  · intro a
    rfl
  · exact ⟨Homeomorph.refl ℍ,isotopicToIdentity_refl,fun _ _ => rfl⟩

private theorem actual_reference_relabel_axial {n : ℕ}
    (Q : CofiniteSurfaceGroup) (P : PeripheralSystem Q.val n)
    {σ : Equiv.Perm (Fin n)} (R : PeripheralRelabelling P σ) (a : PSLAxis Q.val) :
    IsAxial (R.deck a.deck : PSL2) := by
  let L : Fin n → ℝ := fun _ => 0
  let b := original_reference_identity_marking Q P
  let t₀ : BorderedWP.MarkedRepresentation P L :=
    ⟨b.val,(BorderedWP.actual_zero_mixedAdmissible_iff P _).mpr b.property⟩
  let t₁ : BorderedWP.MarkedRepresentation P L := R.move P L t₀
  have ht := (BorderedWP.actual_zero_mixedAdmissible_iff P t₁.val).mp t₁.property
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hne : (R.deck a.deck : PSL2) ≠ 1 := by
    intro he
    have he' : R.deck a.deck = 1 := Subtype.ext he
    apply axial_ne_one hAx
    exact congrArg (fun d : Deck Q.val => (d : PSL2))
      (R.deck.injective (he'.trans R.deck.map_one.symm))
  by_contra hn
  have h := (parabolic_iff_not_axial_of_deck Q.val _ (R.deck a.deck).property hne).mpr hn
  change IsParabolicPSL (t₁.val.hom a.deck) at h
  exact (parabolic_not_axial ((ht.typePreserving a.deck).mp h)) hAx

set_option maxHeartbeats 1300000 in
-- Relabel only the actual zero and positive physical periods and preserve the same marked cut.
/-- All original marked representations with one fixed nonnegative
exterior length vector have an original pants cut with a uniform bound. -/
theorem exists_actual_reference_fixed_length_uniform_pants_cut {Q : CofiniteSurfaceGroup}
    {g n : ℕ} {P : PeripheralSystem Q.val n} (D : ReferencePants Q P g)
    (l : SL2Lift (Deck Q.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    ∃ bound : ℝ, ∀ ρ : BorderedWP.MarkedRepresentation P L,
      ∃ c : Fin (pantsDimension g n) → PSLAxis Q.val, IsSimpleCut Q.val c ∧
        ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ bound := by
  classical
  by_cases hZero : L = fun _ => 0
  · subst L
    let A := 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)
    refine ⟨(8 : ℝ)^pantsDimension g n *
      (A + max 0 (max (2 * (A + 1)) (2 * Real.arcosh (2 + A / (2 * Real.pi))))),?_⟩
    exact actual_reference_zero_marked_uniform_pants_cut D D.stable l
  let Z : Set (Fin n) := {i | L i = 0}
  obtain ⟨a,ha⟩ : ∃ a : ℕ, Fintype.card Z = a := ⟨_,rfl⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, Fintype.card (Zᶜ : Set (Fin n)) = k := ⟨_,rfl⟩
  have hsum : a+k = n := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl Z)
    simpa only [Fintype.card_sum,Fintype.card_fin,ha,hk] using h
  subst n
  let ec : Fin a ≃ Z := Fintype.equivOfCardEq
    (by simpa only [Fintype.card_fin] using ha.symm)
  let ep : Fin k ≃ (Zᶜ : Set (Fin (a+k))) := Fintype.equivOfCardEq
    (by simpa only [Fintype.card_fin] using hk.symm)
  have hk₀ : 0 < k := by
    by_contra! hK
    have h : k = 0 := by omega
    apply hZero
    funext i
    by_contra hi
    exact Fin.elim0 (Fin.cast h (ep.symm ⟨i,hi⟩))
  let σ : Equiv.Perm (Fin (a+k)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr ec ep).trans (Equiv.Set.sumCompl Z))
  let x : PositiveLengths k := ⟨fun j => L (ep j).val,fun j =>
    lt_of_le_of_ne (hL (ep j).val)
      (Ne.symm (show L (ep j).val ≠ 0 from (ep j).property))⟩
  have hLen : L ∘ σ = Fin.append (fun _ : Fin a => 0) x.val := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      have he : σ (Fin.castAdd k j) = (ec j).val := by simp [σ]
      rw [Function.comp_apply,he,Fin.append_left]
      exact (ec j).property
    · intro j
      have he : σ (Fin.natAdd a j) = (ep j).val := by simp [σ]
      rw [Function.comp_apply,he,Fin.append_right]
  obtain ⟨R⟩ := nonempty_peripheralRelabelling P σ
  let χ := 2*g+(a+k)-2
  let B := 2 * Real.pi * (2 * (g : ℝ) + ((a+k : ℕ) : ℝ) - 2)
  refine ⟨(8 : ℝ)^(4*χ) * (2*B + ∑ i, x.val i),?_⟩
  intro ρ
  let ρ₀ : BorderedWP.MarkedRepresentation P
      (Fin.append (fun _ : Fin a => 0) x.val) :=
    ⟨(R.move P L ρ).val,hLen ▸ (R.move P L ρ).property⟩
  obtain ⟨b,hb,hBound⟩ := actual_reference_ordered_mixed_uniform_pants_cut D hk₀ x ρ₀
  obtain ⟨c,hc,hSimple⟩ := exists_geometrically_transported_simple_axes
    Q.val Q.val b hb R.deck R.lift R.lift_equivariant
    (fun i => actual_reference_relabel_axial Q P R (b i))
  refine ⟨c,hSimple,fun i => ?_⟩
  rw [hc]
  exact hBound i

end WP.V5.GenuineChildCut
