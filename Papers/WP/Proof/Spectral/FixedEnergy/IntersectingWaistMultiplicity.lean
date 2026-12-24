import Papers.WP.Proof.Critical.ShortConfigurationRecordingSelectedCutFibers

/-! Uniform marked-piece multiplicity for the actual ordered pants pairs. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace WP.V5.Stage1.FixedEnergy

open Set Finset WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.Critical WP.Critical.ShortConfiguration WP.Critical.PrimitivePacking
open scoped Classical

/-- Every pair of distinct pants waists assigned to one actual marked
component belongs to the primitive pool of that component. The marked
piece is the original intrinsic cut completion and the bound is uniform
over every finite catalogue assigned to it, irrespective of ambient genus. -/
theorem actual_ordered_waist_pairs_per_piece_le {P : WP.PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (Q : IntrinsicPiece (A.model g n X)) (E L : ℝ)
    (hE : (Q.model.negativeEuler : ℝ) ≤ E)
    (s : Finset (Fin 2 → H.Primitive g n X))
    (hshort : ∀ γ ∈ s, ∀ i, H.length (γ i) ≤ L)
    (hcontain : ∀ γ ∈ s, ∀ i,
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (γ i)) ⊆
        Q.point '' intrinsicInterior Q.model) :
    s.card ≤ (primitiveCountBound (4 * Real.pi * E) L) ^ 2 := by
  let pool := Q.model.curves.short L
  let project := fun γ => (A.primitiveEquiv g n X).symm (Q.primitiveProjection γ)
  have hpool : pool.card ≤ primitiveCountBound (4 * Real.pi * E) L :=
    intrinsic_short_card_le E L Q.model Q.double hE
  refine (tuple_card_le_pool_pow s pool project ?_).trans (Nat.pow_le_pow_left hpool 2)
  intro γ hγ i
  obtain ⟨δ,hδ⟩ := Q.lift_interior (A.primitiveEquiv g n X (γ i)) (hcontain γ hγ i)
  have hδlen : Q.model.curves.length δ = H.length (γ i) := by
    rw [← Q.length_preserved δ,hδ,A.length_eq]
  have hδshort : Q.model.curves.length δ ≤ L := hδlen.trans_le (hshort γ hγ i)
  exact ⟨δ, (Q.model.curves.mem_short L δ).mpr hδshort,
    (A.primitiveEquiv g n X).symm_apply_eq.mpr hδ⟩

end WP.V5.Stage1.FixedEnergy
