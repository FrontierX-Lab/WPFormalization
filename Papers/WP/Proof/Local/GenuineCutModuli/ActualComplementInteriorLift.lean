import Papers.WP.Proof.Local.GenuineCutModuli.ActualComplementNativeWords
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.InteriorProjection
import Papers.WP.Proof.Geometry.SourceBorderedClassics.PrimitiveBoundary
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderOrbitCount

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

theorem actual_cut_component_interior_lift {o : T.Orbit g n k}
    {X : G.Moduli g n (fun _ => 0)} {κ : Fin k → H.Primitive g n X}
    {hκ : T.orbitMem o X κ} (E : CutComponentRealization A T o X κ hκ)
    (c : Fin (T.cut o).components) (γ : H.Primitive g n X)
    (hγ : (A.model g n X).curves.trace (A.primitiveEquiv g n X γ) ⊆
      (E.piece c).point '' intrinsicInterior (E.piece c).model) :
    ∃! β : (E.piece c).model.curves.Primitive,
      (E.piece c).model.curves.trace β ⊆ intrinsicInterior (E.piece c).model ∧
      (E.piece c).primitiveProjection β = A.primitiveEquiv g n X γ := by
  let Q := E.piece c
  let d := A.primitiveEquiv g n X γ
  obtain ⟨β, hβ⟩ := Q.lift_interior d hγ
  obtain ⟨x, hx⟩ := primitive_trace_nonempty (A.model g n X) d
  obtain ⟨y, hy, _⟩ := hγ hx
  have hi : Q.model.curves.trace β ⊆ intrinsicInterior Q.model := by
    rcases source_primitive_interior_or_boundary Q.model Q.boundary ⟨y, hy⟩ β with h | ⟨j, hj⟩
    · exact h
    · have he : d = A.primitiveEquiv g n X (κ (E.halfSideEquiv c j).val.1) :=
        hβ.symm.trans ((congrArg Q.primitiveProjection hj.symm).trans (E.boundary_eq c j))
      have h := hγ hx
      rw [E.image_eq] at h
      obtain ⟨hcut, _⟩ := h
      exact False.elim (hcut _ (he ▸ hx))
  refine ⟨β, ⟨hi, hβ⟩, ?_⟩
  intro η hη
  have hj := intrinsicPiece_interior_projection_injective Q
    (source_primitive_trace_injective Q.model)
  exact congrArg Subtype.val (hj (a₁ := ⟨η, hη.1⟩) (a₂ := ⟨β, hi⟩) (hη.2.trans hβ.symm))

variable (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : PantsStarOrbit T g n k) (hn : 2 * k ≤ n)

set_option maxHeartbeats 2700000 in
-- Transport the actual component along equality of the selected old ordered tuple.
theorem fixed_border_orbit_member_unique_interior_lift
    (p : FixedBorderPantsPoint o) (a : T.Orbit g (n - k) r)
    (γ : Fin r → H.Primitive g n p.1) (h : fixedBorderOrbitMember AC Cuts o hn p a γ) :
    let E := Cuts.cut o.val p.1 p.2.val p.2.property
    let c := (pantsOrbitLabelIso T o).vertexEquiv (0 : Fin (k + 1))
    let Q := E.piece c
    ∃! β : Fin r → Q.model.curves.Primitive,
      ∀ i, Q.model.curves.trace (β i) ⊆ intrinsicInterior Q.model ∧
        Q.primitiveProjection (β i) = A.primitiveEquiv g n p.1 (γ i) ∧
        Q.model.curves.length (β i) = H.length (γ i) := by
  intro E c Q
  obtain ⟨m, q, ι, τ, _, hτ, ho, R, c', hc, e, _, _, htr⟩ := h
  have he : τ ∘ ι = p.2.val := funext hτ
  have hQ : (Cuts.cut o.val p.1 (τ ∘ ι) ho).piece c' = Q := by
    dsimp only [Q, E, c]
    subst c'
    let f (s : {κ : Fin k → H.Primitive g n p.1 // T.orbitMem o.val p.1 κ}) :=
      (Cuts.cut o.val p.1 s.val s.property).piece c
    exact congrArg f (show (⟨τ ∘ ι, ho⟩ : {κ // T.orbitMem o.val p.1 κ}) = p.2 from
      Subtype.ext he)
  rw [hQ] at htr
  have hLift i := actual_cut_component_interior_lift E c (γ i) (htr i)
  choose β hβ huniq using hLift
  refine ⟨β, ?_, ?_⟩
  · intro i
    refine ⟨(hβ i).1, (hβ i).2, ?_⟩
    rw [← Q.length_preserved, (hβ i).2, A.length_eq]
  · intro δ hδ
    exact funext fun i => huniq i _ ⟨(hδ i).1, (hδ i).2.1⟩

end WP.V5.Stage1.LiteralCutTransplant
