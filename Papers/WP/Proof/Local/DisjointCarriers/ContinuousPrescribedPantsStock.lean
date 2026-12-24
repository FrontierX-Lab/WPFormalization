import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ContinuousActualMarkedPants
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

/-! The literal trinion family directly fills each original labelled vertex
of a varying prescribed pants graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.Representation
open WP.V5.Local.FN WP.V5.Local.BorderedWP WP.V5.Local.BorderedWP.TraceCoordinates

private theorem exists_continuous_marked_trinion_by_count {n : ℕ}
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n) (E : ReferencePants R P 0)
    (hn : n = 3) :
    let X := {L : Fin n → ℝ // ∀ i, 0 ≤ L i}
    ∃ rho : ∀ L : X, MarkedRepresentation P L.val, Continuous (fun L => (rho L).val) := by
  subst n
  exact exists_continuous_actual_marked_pants R P E

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} (W₀ : ClassicalWPSource S)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀ c, Stable (D.genus c) (D.boundaryCount c))
  {X : Type*} [TopologicalSpace X]

/-- Each original refined trinion gets its own literal reference marking
and its exact labelled cuff lengths throughout the moving graph. -/
theorem exists_continuous_prescribed_pants_stock
    (hPants : ∀ c, D.genus c = 0 ∧ D.boundaryCount c = 3)
    (x : X → PositiveLengths r) (hx : Continuous x) :
    ∃ ρ : ∀ t c, PieceRepresentation W₀ D st (x t).val c,
      ∀ c, Continuous (fun t => (ρ t c).val) := by
  classical
  have hVertex (c : Fin D.components) :
      ∃ ρ : ∀ t, PieceRepresentation W₀ D st (x t).val c, Continuous (fun t => (ρ t).val) := by
    let C := W₀.typeData (D.genus c) (D.boundaryCount c) (st c)
    let E : ReferencePants C.reference C.referencePeripheral 0 := (hPants c).1 ▸ C.pants
    obtain ⟨F, hF⟩ := exists_continuous_marked_trinion_by_count
      C.reference C.referencePeripheral E (hPants c).2
    let L (t : X) : {L : Fin (D.boundaryCount c) → ℝ // ∀ i, 0 ≤ L i} :=
      ⟨D.boundaryLengths (x t).val c, (cutLengthFace D (x t) c).nonnegative⟩
    have hLen : Continuous (fun t => D.boundaryLengths (x t).val c) := by
      apply continuous_pi
      intro i
      obtain ⟨s, rfl⟩ := (Fintype.equivFin (D.Boundary c)).surjective i
      cases s with
      | inl j =>
        simpa only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply] using
          (continuous_const : Continuous (fun _ : X => (0 : ℝ)))
      | inr s =>
        have hEval : Continuous (fun t => (x t).val s.val.1) :=
          (continuous_apply s.val.1).comp (continuous_subtype_val.comp hx)
        simpa only [MulticurveCutData.boundaryLengths, Equiv.symm_apply_apply] using hEval
    have hL : Continuous L := hLen.subtype_mk _
    exact ⟨fun t => F (L t), hF.comp hL⟩
  choose Q hQ using hVertex
  exact ⟨fun t c => Q c t, hQ⟩

end WP.V5.Stage1.DisjointCarriers
