import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedPantsFromEscapingEnds

/-! A whole original oriented trinion stock with any mixture of actual
cusps and geodesic ends belongs to the exact marked length slice. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Topology Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.ReindexedCut
open WP.V5.Local.MarkedReference (plane_isotopicToIdentity_composition)
open WP.V5.Local.BasedCarrier (axisSet IsAxial)

/-- The actual escapability and physical catalogue of arbitrary labelled
ends supply the marked geometric representation on the same trinion. -/
theorem exists_marked_mixed_pants_of_escaping_model
    (R : CofiniteSurfaceGroup) (T : SurfaceGroup) (P : PeripheralSystem R.val 3)
    (l : SL2Lift (Deck T)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : OrbitSurface R.val ≃ₜ OrbitSurface T) (d : Fin 3 → l.group)
    (hp : ∀ i (a : l.group) (m : ℕ), 2 ≤ m → a ^ m ≠ d i)
    (hDistinct : ∀ i j, i ≠ j →
      ¬ pslConjugateOrInverse (l.equivalence (d i)) (l.equivalence (d j)))
    (hEsc : ∀ (i : Fin 3) (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)),
      IsCompact K → ∃ (x : ℍ) (p : Path x (d i • x)), ∀ t,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (p t) ∉ K)
    (L : Fin 3 → ℝ) (hL : ∀ i, 0 ≤ L i)
    (hCusps : ∀ b : Deck T, IsParabolicPSL (b : PSL2) ↔
      ∃ i : Fin 3, L i = 0 ∧ PowerClass (l.equivalence (d i)) b)
    (hWall : ∀ i, 0 < L i →
      IsAxial (l.equivalence (d i) : PSL2) ∧
      physicalLength (l.equivalence (d i) : PSL2) = L i ∧
      axisSet (l.equivalence (d i) : PSL2) ⊆ frontier (CoreCover.coreDomain (Deck T)))
    (hInterior : (interior (CoreCover.coreDomain (Deck T))).Nonempty)
    (hArea : BorderedWP.convexCoreArea T ≠ ⊤) :
    Nonempty (BorderedWP.MarkedRepresentation P L) := by
  obtain ⟨F,e,σ,hIso,hF,hLabel⟩ :=
    exists_oriented_marking_matching_escaping_ends R T P l h d hp hDistinct hEsc
  obtain ⟨r⟩ := nonempty_peripheralRelabelling P σ
  let E := r.deck.trans e
  let ρ : Representation R := ⟨(Deck T).subtype.comp E.toMonoidHom⟩
  have hLabels (j : Fin 3) : pslConjugateOrInverse (E (P.generator j)) (l.equivalence (d j)) :=
    pslConjugate_trans (pslConjugate_symm (pslConjugateOrInverse_map e (r.peripheral j))) (hLabel j)
  have hRange : ρ.hom.range = Deck T := by
    change ((Deck T).subtype.comp E.toMonoidHom).range = Deck T
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr E.surjective, Subgroup.map_top,
      Subgroup.range_subtype]
  have hDisc : DiscreteTopology ρ.hom.range := hRange.symm ▸ T.property.1
  have hTF : TorsionFree ρ.hom.range := hRange.symm ▸ T.property.2
  have hImage : representationImage R ρ hDisc hTF = T := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.ext
    ext x
    change x ∈ ρ.hom.range ↔ x ∈ Deck T
    rw [hRange]
  have hMark : HasGeometricMarking R ρ := by
    refine ⟨r.lift.trans F, plane_isotopicToIdentity_composition r.lift_isotopy hIso,?_⟩
    intro b z
    change F (r.lift ((b : PSL2) • z)) = (e (r.deck b) : PSL2) • F (r.lift z)
    rw [r.lift_equivariant,hF]
  refine ⟨⟨ρ,?_⟩⟩
  refine {
    nonnegative := hL
    faithful := Subtype.val_injective.comp E.injective
    discrete := hDisc
    torsionFree := hTF
    marking := hMark
    cusps := fun b => ?_
    boundary_axial := fun i hi => axial_of_conjugateOrInverse _ _ (hLabels i) (hWall i hi).1
    boundary_length := fun i hi => ?_
    boundary_frontier := fun i hi => ?_
    core_interior_nonempty := by rwa [hRange]
    core_finite := by rwa [hImage] }
  · change IsParabolicPSL (E b : PSL2) ↔ _
    rw [hCusps]
    constructor
    · rintro ⟨i,hi,hp⟩
      obtain ⟨c,m,hm,he⟩ := (powerClass_equiv E _ b).mp
        ((powerClass_of_conjugateOrInverse _ _ _ (hLabels i)).mp hp)
      exact ⟨i,c,m,hi,hm,he⟩
    · rintro ⟨i,c,m,hi,hm,he⟩
      exact ⟨i,hi,(powerClass_of_conjugateOrInverse _ _ _ (hLabels i)).mpr
        ((powerClass_equiv E _ b).mpr ⟨c,m,hm,he⟩)⟩
  · change physicalLength (E (P.generator i) : PSL2) = _
    rw [←physicalLength_of_conjugateOrInverse T _ _ (hLabels i)]
    exact (hWall i hi).2.1
  · rw [hRange]
    exact frontier_of_conjugateOrInverse T _ _ (hLabels i) (hWall i hi).2.2

end WP.V5.BoundaryRelabelProposal
