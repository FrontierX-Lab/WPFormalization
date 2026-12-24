import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualPhysicalRelabelRepresentations
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.QuotientMeasureRelabelling

/-! The original zero-length WP measure and its physical cusp labels are
transported by the same marked FN relabeling. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory
open scoped MatrixGroups

universe u v w

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}

/-- The marked FN transition and the original cusp generators descend
through the same zero-fibre moduli equivalences. -/
theorem actual_source_cusp_relabel_of_marked_zero_transport (W : ClassicalWPSource SB)
    (S : ClassicalBorderedSlices W) (g n : ℕ) (hs : WP.Stable g n)
    (σ : Equiv.Perm (Fin n))
    (r : PeripheralRelabelling (W.typeData g n hs).referencePeripheral σ)
    (hMarked : let F := (S.typeSource g n hs).family
      MeasurePreserving (r.markedHomeomorph (W.typeData g n hs).referencePeripheral (fun _ => 0))
        (BorderedWP.markedFNMeasure (F.coordinates (fun _ => 0) (fun _ => le_rfl)))
        (BorderedWP.markedFNMeasure (F.coordinates (fun _ => 0) (fun _ => le_rfl)))) :
    ∃ e : G.Moduli g n (fun _ => 0) ≃ᵐ G.Moduli g n (fun _ => 0),
      MeasurePreserving e (G.wpMeasure g n (fun _ => 0)) (G.wpMeasure g n (fun _ => 0)) ∧
      ∀ (X : G.Moduli g n (fun _ => 0)) (i : Fin n),
        let C := (W.typeData g n hs).sourceCusps X
        let D := (W.typeData g n hs).sourceCusps (e X)
        ∃ a : PSL2,
          (Deck (SB.group g n hs X)).map (MulAut.conj a).toMonoidHom =
            Deck (SB.group g n hs (e X)) ∧
          (a * (C.peripheral.generator (σ i) : PSL2) * a⁻¹ = (D.peripheral.generator i : PSL2) ∨
           a * (C.peripheral.generator (σ i) : PSL2) * a⁻¹ =
            (D.peripheral.generator i : PSL2)⁻¹) := by
  let T := W.typeData g n hs
  let D := S.typeSource g n hs
  let Z : Fin n → ℝ := fun _ => 0
  let b := D.toOriginal Z (fun _ => le_rfl)
  let m := (r.moduliHomeomorph T.referencePeripheral Z).toMeasurableEquiv
  let e := (b.symm.trans m).trans b
  refine ⟨e, (D.measure_preserving Z _).comp ?_, ?_⟩
  · exact (moduli_measurePreserving_of_marked D.family r Z _ hMarked).comp
      ((D.measure_preserving Z _).symm b)
  · intro X i C C'
    obtain ⟨ρ, hρ⟩ : ∃ ρ : BorderedWP.MarkedRepresentation T.referencePeripheral Z,
        BorderedWP.toModuli ρ = b.symm X := Quot.exists_rep (b.symm X)
    let τ := r.move T.referencePeripheral Z ρ
    have hX : b (BorderedWP.toModuli ρ) = X := hρ ▸ b.apply_symm_apply X
    have heX : b (BorderedWP.toModuli τ) = e X := by
      change b (BorderedWP.toModuli τ) = b (m (b.symm X))
      rw [← hρ]
      rfl
    have hρ' := BorderedWP.zero_same_labelled_source T D.family ρ
    have hτ' := BorderedWP.zero_same_labelled_source T D.family τ
    have hb (γ : BorderedWP.MarkedRepresentation T.referencePeripheral Z) :
        b (BorderedWP.toModuli γ) =
          BorderedWP.zeroToOriginal T D.family (BorderedWP.toModuli γ) := by
      exact congrFun D.zero_toOriginal _
    rw [← hb, hX] at hρ'
    rw [← hb, heX] at hτ'
    exact actual_source_peripheral_relabel_of_precomposition T.referencePeripheral r _ _
      (fun _ => rfl) C.peripheral C'.peripheral hρ' hτ' i

end WP.V5.CuspOpening
