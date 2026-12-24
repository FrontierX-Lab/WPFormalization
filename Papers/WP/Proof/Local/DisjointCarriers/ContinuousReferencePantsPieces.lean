import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ContinuousActualMarkedPants
import Papers.WP.Proof.External.MulticurveCutData
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! The original continuous trinion stock uses the supplied reference
markings at the vertices of the actual physical pants graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.External WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.Statements WP.V5.Local.BorderedWP.TraceCoordinates WP.V5.GenuineChildCut

variable {n r : ℕ} (D : MulticurveCutData n r)
  {R : Fin D.components → CofiniteSurfaceGroup}
  (P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c))
  (U : ∀ c, ReferencePants (R c) (P c) (D.genus c))
  (hg : ∀ c, D.genus c = 0) (hn : ∀ c, D.boundaryCount c = 3)
  {X : Type*} [TopologicalSpace X]

private theorem continuous_marked_stock_of_trinion_indices {a b : ℕ}
    (Q : CofiniteSurfaceGroup) (P₀ : PeripheralSystem Q.val b)
    (D₀ : ReferencePants Q P₀ a) (ha : a = 0) (hb : b = 3) :
    let T := {L : Fin b → ℝ // ∀ i, 0 ≤ L i}
    ∃ ρ : ∀ L : T, BorderedWP.MarkedRepresentation P₀ L.val, Continuous (fun L => (ρ L).val) := by
  subst a
  subst b
  exact exists_continuous_actual_marked_pants Q P₀ D₀

include U hg hn

/-- Any continuous nonnegative physical end lengths on the supplied
original trinions give simultaneous continuous marked holonomies. -/
theorem exists_actual_continuous_reference_pants_pieces
    (L : ∀ c, X → Fin (D.boundaryCount c) → ℝ)
    (hL : ∀ c, Continuous (L c)) (hNonnegative : ∀ c t i, 0 ≤ L c t i) :
    ∃ ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (L c t),
      ∀ c, Continuous (fun t => (ρ t c).val) := by
  have hVertex (c : Fin D.components) :
      ∃ ρ : ∀ t, BorderedWP.MarkedRepresentation (P c) (L c t),
        Continuous (fun t => (ρ t).val) := by
    obtain ⟨ρ,hρ⟩ := continuous_marked_stock_of_trinion_indices (R c) (P c) (U c) (hg c) (hn c)
    let f (t : X) : {L₀ : Fin (D.boundaryCount c) → ℝ // ∀ i, 0 ≤ L₀ i} :=
      ⟨L c t,hNonnegative c t⟩
    have hf : Continuous f := (hL c).subtype_mk _
    exact ⟨fun t => ρ (f t),hρ.comp hf⟩
  choose ρ hρ using hVertex
  exact ⟨fun t c => ρ c t,hρ⟩

/-- Vary the original internal waist lengths simultaneously, with every
external cusp retained on the supplied marked trinion reference. -/
theorem exists_actual_continuous_reference_cofinite_pants_pieces
    (x : X → PositiveLengths r) (hx : Continuous x) :
    ∃ ρ : ∀ t c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths (x t).val c),
      ∀ c, Continuous (fun t => (ρ t c).val) := by
  let L (c : Fin D.components) (t : X) := D.boundaryLengths (x t).val c
  have hL (c : Fin D.components) : Continuous (L c) := by
    apply continuous_pi
    intro i
    unfold L MulticurveCutData.boundaryLengths
    cases h : (Fintype.equivFin (D.Boundary c)).symm i with
    | inl j => exact continuous_const
    | inr e => exact (continuous_apply e.val.1).comp (continuous_subtype_val.comp hx)
  have hPos (c : Fin D.components) (t : X) (i : Fin (D.boundaryCount c)) : 0 ≤ L c t i := by
    unfold L MulticurveCutData.boundaryLengths
    split
    · exact le_rfl
    · exact ((x t).property _).le
  exact exists_actual_continuous_reference_pants_pieces D P U hg hn L hL hPos

end WP.V5.Stage1.DisjointCarriers
