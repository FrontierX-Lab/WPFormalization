import Papers.WP.Proof.AlgebraicGeometry.ActualClosedConnectedFibreComposition
import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedMarkedIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualStableNormalizedComponentNodeBound
import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian

/-! Apply the component bound directly to an original geometric stable family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {g m : ℕ}
  (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g m)

private abbrev X := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev s := F.prestable.marks
private abbrev Q := pullback.snd (q F) (𝟙 (Spec (CommRingCat.of K)))
private abbrev p := pullback.fst (q F) (𝟙 (Spec (CommRingCat.of K)))

omit [IsAlgClosed K] [CharZero K] in
private theorem identityFibre_over : p F ≫ q F = Q F := by
  rw [pullback.condition, Category.comp_id]

omit [IsAlgClosed K] [CharZero K] in
private def identityFibreIso :
    MarkedFamilyIso (q F) (Q F) (s F) (fibreMarks F.prestable (𝟙 _)) where
  iso := (asIso (p F)).symm
  hom_over := by
    change inv (p F) ≫ Q F = q F
    rw [← identityFibre_over F, IsIso.inv_hom_id_assoc]
  marks i := by
    apply (cancel_mono (p F)).mp
    change ((s F i) ≫ inv (p F)) ≫ p F = fibreMarks F.prestable (𝟙 _) i ≫ p F
    simp [fibreMarks, p]

omit [CharZero K] in
private theorem totalMarkedAutos_finite : Finite (MarkedFamilyIso (q F) (q F) (s F) (s F)) := by
  let _ := F.stable K (𝟙 (Spec (CommRingCat.of K)))
  let a := identityFibreIso F
  refine Finite.of_injective (fun b => a.symm.trans (b.trans a)) ?_
  intro b c h
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  have hh := congrArg (fun x : MarkedFamilyIso (Q F) (Q F)
    (fibreMarks F.prestable (𝟙 _)) (fibreMarks F.prestable (𝟙 _)) => x.iso.hom) h
  change a.iso.inv ≫ (b.iso.hom ≫ a.iso.hom) = a.iso.inv ≫ (c.iso.hom ≫ a.iso.hom) at hh
  exact (cancel_mono a.iso.hom).mp ((cancel_epi a.iso.inv).mp hh)

omit [CharZero K] [IsAlgClosed K] in
/-- The original family over the field, with the identity base change removed. -/
theorem field_fibre : PrestableFieldFibre (q F) g := by
  have he : inv (p F) ≫ Q F = q F := by
    rw [← identityFibre_over, IsIso.inv_hom_id_assoc]
  exact prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso (p F)).symm he

set_option maxHeartbeats 1700000 in
-- Relate the given finite automorphism group and the actual smooth marks to the normalization.
/-- Stable component count on the original geometric fibre, with no prescribed indexing. -/
theorem stable_component_bound (hr : 2 < 2 * g + m) :
    Nat.card (IrreducibleComponent (X F)) + 2 ≤ 2 * g + m := by
  let : IsProper (q F) := F.prestable.proper
  let : Flat (q F) := F.prestable.flat
  let : GeometricallyReduced (q F) := F.prestable.reduced
  let : GeometricallyConnected (q F) := F.prestable.connected
  let : ConnectedSpace (X F) :=
    actualConnectedSpace_of_closedGeometricallyConnected (q F) (q F).isClosedMap
  let : IsReduced (X F) := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (q F)
  let : IsLocallyNoetherian (X F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let : IsNoetherian (X F) := ⟨⟩
  let _ := totalMarkedAutos_finite F
  let C := IrreducibleComponent (X F)
  let : Finite C := (NoetherianSpace.finite_irreducibleComponents (α := ↥(X F))).to_subtype
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(X F))
  let : Nonempty C :=
    ⟨⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩⟩
  let : Fintype C := Fintype.ofFinite C
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt (Fintype.card_pos (α := C)))
  let e := (finCongr hl.symm).trans (Fintype.equivFin C).symm
  let B := field_fibre F
  have hSmooth (k : Fin m) : SmoothAt (q F) (s F k (IsLocalRing.closedPoint K)) := by
    let W := F.prestable.smoothMarks k
    let _ : IsOpenImmersion W.j := W.open_j
    let _ : Smooth (W.j ≫ q F) := W.smooth
    have h := actualNodal_smoothOpen_smoothAt (q F) B.nodal W.j
      (W.sectionLift (IsLocalRing.closedPoint K))
    change SmoothAt (q F) ((W.sectionLift ≫ W.j) (IsLocalRing.closedPoint K)) at h
    rw [W.factor] at h
    exact h
  have hh := actualStableNormalizedComponentAndNodeCount_bound (q F) e (s F)
    F.prestable.section_eq B.nodal B.dimension.le hSmooth hr B.genus
  change Nat.card C + 2 ≤ _
  rw [Nat.card_eq_fintype_card, hl]
  exact hh.1

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
