import Papers.WP.Proof.Local.DisjointCarriers.ContinuousReferencePantsPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFixedMarkedPantsFN
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.MarkedFrickeConjugation

/-! Continuous physical trinion stock through the actual supplied based marking. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource

private theorem actual_trinion_conjugation_through
    {R : CofiniteSurfaceGroup} {a b : ℕ} {P : PeripheralSystem R.val b}
    (U : ReferencePants R P a) (ha : a = 0) (hb : b = 3) {L : Fin b → ℝ}
    (ρ σ : MarkedRepresentation P L) :
    ∃ c : PSL2, markedFrickeConjugate c ρ = σ := by
  subst a b
  obtain ⟨c, hc⟩ := TraceCoordinates.actual_original_pants_representations_conjugate R P U L σ ρ
  refine ⟨c, Subtype.ext ?_⟩
  apply (show Function.Injective (fun v : Representation R => v.hom) from by
    rintro ⟨u⟩ ⟨v⟩ hEq
    exact congrArg Representation.mk hEq)
  ext w
  rw [markedFrickeConjugate_hom]
  rw [hc w]
  group

/-- The continuously varying marked pieces may start at the given based
representatives themselves, with every original word retained. -/
theorem exists_actual_continuous_reference_pants_pieces_through
    {n r : ℕ} (D : MulticurveCutData n r)
    {R : Fin D.components → CofiniteSurfaceGroup}
    (P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c))
    (U : ∀ c, ReferencePants (R c) (P c) (D.genus c))
    (hg : ∀ c, D.genus c = 0) (hn : ∀ c, D.boundaryCount c = 3)
    {X : Type*} [TopologicalSpace X] (s : X)
    (L : ∀ c, X → Fin (D.boundaryCount c) → ℝ)
    (hL : ∀ c, Continuous (L c)) (hNonnegative : ∀ c t i, 0 ≤ L c t i)
    (ρ₀ : ∀ c, MarkedRepresentation (P c) (L c s)) :
    ∃ ρ : ∀ t c, MarkedRepresentation (P c) (L c t),
      (∀ c, Continuous (fun t => (ρ t c).val)) ∧ ∀ c, ρ s c = ρ₀ c := by
  obtain ⟨ρ, hρ⟩ := exists_actual_continuous_reference_pants_pieces D P U hg hn L hL hNonnegative
  choose k hk using fun c => actual_trinion_conjugation_through (U c) (hg c) (hn c) (ρ s c) (ρ₀ c)
  refine ⟨fun t c => markedFrickeConjugate (k c) (ρ t c), fun c => ?_, hk⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  have hEval := (continuous_representation_evaluation (R c) w).comp (hρ c)
  have hConjugate : Continuous (fun t : X => k c * (ρ t c).val.hom w * (k c)⁻¹) :=
    (continuous_const.mul hEval).mul continuous_const
  refine hConjugate.congr fun t => ?_
  exact (markedFrickeConjugate_hom (k c) (ρ t c) w).symm

private theorem exists_actual_continuous_trinion_through
    {R : CofiniteSurfaceGroup} {a b : ℕ} {P : PeripheralSystem R.val b}
    (U : ReferencePants R P a) (ha : a = 0) (hb : b = 3)
    {X : Type*} [TopologicalSpace X] (s : X) (L : X → Fin b → ℝ)
    (hL : Continuous L) (hNonnegative : ∀ t i, 0 ≤ L t i)
    (ρ₀ : MarkedRepresentation P (L s)) :
    ∃ ρ : ∀ t, MarkedRepresentation P (L t), Continuous (fun t => (ρ t).val) ∧ ρ s = ρ₀ := by
  subst a b
  obtain ⟨stock, hStock⟩ :=
    TraceCoordinates.exists_continuous_actual_marked_pants R P U
  let p (t : X) : {x : Fin 3 → ℝ // ∀ i, 0 ≤ x i} := ⟨L t, hNonnegative t⟩
  have hp : Continuous p := hL.subtype_mk _
  let ρ (t : X) := stock (p t)
  have hρ : Continuous (fun t => (ρ t).val) := hStock.comp hp
  obtain ⟨k, hk⟩ := actual_trinion_conjugation_through U rfl rfl (ρ s) ρ₀
  refine ⟨fun t => markedFrickeConjugate k (ρ t), ?_, hk⟩
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro w
  have hEval := (continuous_representation_evaluation R w).comp hρ
  have hConjugate : Continuous (fun t : X => k * (ρ t).val.hom w * k⁻¹) :=
    (continuous_const.mul hEval).mul continuous_const
  exact hConjugate.congr fun t => (markedFrickeConjugate_hom k (ρ t) w).symm

/-- The actual exterior pieces can stay fixed during a deformation of the
trinion pieces. At the initial parameter each based marking is the supplied one. -/
theorem exists_actual_continuous_reference_pieces_through_with_fixed_vertices
    {n r : ℕ} (D : MulticurveCutData n r)
    {R : Fin D.components → CofiniteSurfaceGroup}
    (P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c))
    (U : ∀ c, ReferencePants (R c) (P c) (D.genus c))
    {X : Type*} [TopologicalSpace X] (s : X)
    (L : ∀ c, X → Fin (D.boundaryCount c) → ℝ)
    (hL : ∀ c, Continuous (L c)) (hNonnegative : ∀ c t i, 0 ≤ L c t i)
    (hShape : ∀ c, (D.genus c = 0 ∧ D.boundaryCount c = 3) ∨ ∀ t, L c t = L c s)
    (ρ₀ : ∀ c, MarkedRepresentation (P c) (L c s)) :
    ∃ ρ : ∀ t c, MarkedRepresentation (P c) (L c t),
      (∀ c, Continuous (fun t => (ρ t c).val)) ∧ ∀ c, ρ s c = ρ₀ c := by
  have hAt (c : Fin D.components) :
      ∃ ρ : ∀ t, MarkedRepresentation (P c) (L c t),
        Continuous (fun t => (ρ t).val) ∧ ρ s = ρ₀ c := by
    rcases hShape c with ⟨hg, hn⟩ | hFixed
    · exact exists_actual_continuous_trinion_through (U c) hg hn s (L c) (hL c)
        (hNonnegative c) (ρ₀ c)
    · let ρ (t : X) : MarkedRepresentation (P c) (L c t) :=
        ⟨(ρ₀ c).val, (hFixed t).symm ▸ (ρ₀ c).property⟩
      exact ⟨ρ, continuous_const, Subtype.ext rfl⟩
  choose ρ hρ hBefore using hAt
  exact ⟨fun t c => ρ c t, hρ, hBefore⟩

end WP.V5.Stage1.DisjointCarriers
