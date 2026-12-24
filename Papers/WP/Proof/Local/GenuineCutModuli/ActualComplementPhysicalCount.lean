import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementIntrinsicCount

/-! The original physical K.11 count has a multiplicity-one expression on the complement. -/
/-! Multiplicity one for interior curves in the actual complement of a fixed pants star. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function
open scoped ENNReal
namespace WP.V5.Stage1.LiteralCutTransplant
open WP WP.External WP.RandomGeometry WP.Critical WP.Critical.PantsCluster
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Critical.DisjointPants WP.V5.Stage1.BorderedClassics
open WP.V5.Stage1.TrueCutExpectation WP.V5.Stage1.MovingEdgeBoundaryCost

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H} {g n k r : ℕ}
variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)

set_option maxHeartbeats 3300000 in
-- Compare the dependent chart of the original marked point with its primitive projection.
theorem fixed_border_orbit_simplex_interior_card
    (p : FixedBorderPantsPoint o) (a : T.Orbit g (n - k) r) (b : ℝ) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    let proj (β : Fin r → Q.model.curves.Primitive) (i : Fin r) :=
      (A.primitiveEquiv g n p.1).symm (Q.primitiveProjection (β i))
    fixedBorderOrbitSimplexCount AC Cuts o hn p a b =
      (Nat.card {β : {β : Fin r → Q.model.curves.Primitive //
        (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) ∧
          fixedBorderOrbitMember AC Cuts o hn p a (proj β)} //
            (∑ i, Q.model.curves.length (β.val i)) ≤ b} : ℝ≥0∞) := by
  intro E c Q proj
  let U := {β : {β : Fin r → Q.model.curves.Primitive //
    (∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model) ∧
      fixedBorderOrbitMember AC Cuts o hn p a (proj β)} //
        (∑ i, Q.model.curves.length (β.val i)) ≤ b}
  let V := {γ : Fin r → H.Primitive g n p.1 //
    fixedBorderOrbitMember AC Cuts o hn p a γ ∧ (∑ i, H.length (γ i)) ≤ b}
  have he (β : Fin r → Q.model.curves.Primitive) (i) :
      A.primitiveEquiv g n p.1 (proj β i) = Q.primitiveProjection (β i) :=
    (A.primitiveEquiv g n p.1).apply_symm_apply _
  have hlen (β : Fin r → Q.model.curves.Primitive) (i) :
      H.length (proj β i) = Q.model.curves.length (β i) := by
    rw [← A.length_eq, he, Q.length_preserved]
  let f : U → V := fun β => ⟨proj β.val.val, β.val.property.2, by
    simp only [hlen]
    exact β.property⟩
  have hf : Bijective f := by
    constructor
    · intro β δ h
      apply Subtype.ext
      apply Subtype.ext
      funext i
      have hγ : proj β.val.val i = proj δ.val.val i := congrFun (congrArg Subtype.val h) i
      have hproj := congrArg (A.primitiveEquiv g n p.1) hγ
      rw [he, he] at hproj
      have hi := intrinsicPiece_interior_projection_injective Q
        (source_primitive_trace_injective Q.model)
      exact congrArg Subtype.val (hi
        (a₁ := ⟨β.val.val i, β.val.property.1 i⟩)
        (a₂ := ⟨δ.val.val i, δ.val.property.1 i⟩) hproj)
    · intro γ
      obtain ⟨β, hβ, _⟩ :=
        fixed_border_orbit_member_unique_interior_lift AC Cuts o hn p a γ.val γ.property.1
      have hp : proj β = γ.val := by
        funext i
        apply (A.primitiveEquiv g n p.1).injective
        rw [he]
        exact (hβ i).2.1
      refine ⟨⟨⟨β, fun i => (hβ i).1, hp.symm ▸ γ.property.1⟩, ?_⟩, Subtype.ext hp⟩
      exact (Finset.sum_congr rfl (fun i _ => (hβ i).2.2)).trans_le γ.property.2
  exact congrArg Nat.cast (Nat.card_congr (Equiv.ofBijective f hf).symm)

end WP.V5.Stage1.LiteralCutTransplant
