import Papers.WP.Proof.Local.GenuineCutModuli.OriginalZeroMarkedPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrderedMixedPantsBound
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedRelabelling

/-! The actual complete and mixed quantitative cuts provide one pants
bound on each fixed original labelled physical boundary-length slice. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.FN
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.CutTree
open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) (J : ClassicalBorderedSlices W)

private theorem reference_relabel_axial {g n : ℕ} {st : WP.Stable g n}
    (T : ClassicalWPTypeSource SB g n st) {σ : Equiv.Perm (Fin n)}
    (R : PeripheralRelabelling T.referencePeripheral σ) (a : PSLAxis T.reference.val) :
    IsAxial (R.deck a.deck : PSL2) := by
  let P := T.referencePeripheral
  let L : Fin n → ℝ := fun _ => 0
  let t₀ : BorderedWP.MarkedRepresentation P L :=
    ⟨T.referenceMarking.val,(BorderedWP.actual_zero_mixedAdmissible_iff P _).mpr
      T.referenceMarking.property⟩
  let t₁ : BorderedWP.MarkedRepresentation P L := R.move P L t₀
  have ht := (BorderedWP.actual_zero_mixedAdmissible_iff P t₁.val).mp t₁.property
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hne : (R.deck a.deck : PSL2) ≠ 1 := by
    intro he
    have he' : R.deck a.deck = 1 := Subtype.ext he
    apply axial_ne_one hAx
    exact congrArg (fun d : Deck T.reference.val => (d : PSL2))
      (R.deck.injective (he'.trans R.deck.map_one.symm))
  by_contra hn
  have h := (parabolic_iff_not_axial_of_deck T.reference.val _
    (R.deck a.deck).property hne).mpr hn
  change IsParabolicPSL (t₁.val.hom a.deck) at h
  exact (parabolic_not_axial ((ht.typePreserving a.deck).mp h)) hAx

set_option maxHeartbeats 1500000 in
-- The relabelled positive and zero entries are exact in their dependent Fin types.
/-- A fixed actual physical boundary-length face has a uniform bound
for full actual geodesic pants cuts in its original marked group. -/
theorem exists_actual_fixed_length_uniform_pants_cut_native {g n : ℕ} (st : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let T := W.typeData g n st
    ∃ bound : ℝ, ∀ ρ : BorderedWP.MarkedRepresentation T.referencePeripheral L,
      ∃ c : Fin (pantsDimension g n) → PSLAxis T.reference.val, IsSimpleCut T.reference.val c ∧
        ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ bound := by
  intro T
  classical
  by_cases hZero : L = fun _ => 0
  · subst L
    let A := 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)
    refine ⟨(8 : ℝ)^pantsDimension g n *
      (A + max 0 (max (2 * (A + 1)) (2 * Real.arcosh (2 + A / (2 * Real.pi))))),?_⟩
    exact actual_zero_marked_uniform_pants_cut T l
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
  obtain ⟨R⟩ := nonempty_peripheralRelabelling T.referencePeripheral σ
  let B := 2 * Real.pi * (2 * (g : ℝ) + ((a+k)+k : ℕ) - 2)
  refine ⟨(8 : ℝ)^pantsDimension g ((a+k)+k) * (B + ∑ i, x.val i),?_⟩
  intro ρ
  let ρ₀ : BorderedWP.MarkedRepresentation T.referencePeripheral
      (Fin.append (fun _ : Fin a => 0) x.val) :=
    ⟨(R.move T.referencePeripheral L ρ).val,hLen ▸ (R.move T.referencePeripheral L ρ).property⟩
  obtain ⟨b,hb,hBound⟩ := actual_ordered_mixed_uniform_pants_cut_native W st hk₀ x ρ₀
  obtain ⟨c,hc,hSimple⟩ := exists_geometrically_transported_simple_axes
    T.reference.val T.reference.val b hb R.deck R.lift R.lift_equivariant
    (fun i => reference_relabel_axial T R (b i))
  refine ⟨c,hSimple,fun i => ?_⟩
  rw [hc]
  exact hBound i

include J in
/-- A fixed actual physical boundary-length face has a uniform bound
for full actual geodesic pants cuts in its original marked group. -/
theorem exists_actual_fixed_length_uniform_pants_cut {g n : ℕ} (st : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n st).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    let T := W.typeData g n st
    ∃ bound : ℝ, ∀ ρ : BorderedWP.MarkedRepresentation T.referencePeripheral L,
      ∃ c : Fin (pantsDimension g n) → PSLAxis T.reference.val, IsSimpleCut T.reference.val c ∧
        ∀ i, physicalLength (ρ.val.hom (c i).deck) ≤ bound :=
  exists_actual_fixed_length_uniform_pants_cut_native W st l L hL

end WP.V5.GenuineChildCut
