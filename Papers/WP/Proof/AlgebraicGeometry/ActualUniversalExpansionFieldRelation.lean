import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGluedFieldDichotomy
import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionFieldUnstable
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalIsomorphismTest

/-! Equality of the two contraction relations on every geometric fibre of the expansion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (ground : S ⟶ Spec (CommRingCat.of ℂ)) (F : StableMarkedCurveFamily S g 0)
    (s : S ⟶ F.prestable.curve) (hs : s ≫ F.prestable.projection = 𝟙 S)
    (h : 2 < 2 * g) (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev E := actualMarkedFamilyOfUniversalSection F s
private abbrev p := (E F s).prestable.projection
private abbrev q := F.prestable.projection
private abbrev c := actualUniversalExpansionBaseChange F s hs y
private abbrev d := actualForgetOnlyMarkPulledComparison ground (E F s) h y
private abbrev t := actualContractionBaseChangedMark (q F) s hs y
private abbrev empty {A B : Scheme.{0}} (_ : A ⟶ B) : Fin 0 → (B ⟶ A) := Fin.elim0
local notation "k₀" => IsLocalRing.closedPoint K

set_option maxRecDepth 5600 in
set_option maxHeartbeats 4000000 in
-- Compare the two nested pullbacks defining geometric automorphism groups.
/-- The expansion and stabilization are simultaneously invertible, even on a
test whose chosen section lies in the singular locus. -/
theorem actualUniversalExpansion_field_isIso_iff :
    IsIso (d ground F s h y) ↔ IsIso (c F s hs y) := by
  constructor
  · intro hd
    refine (actualUniversalExpansionBaseChange_iso_or_unstable F s hs h y).resolve_right ?_
    intro bad
    let r := pullback.snd (p F s) y
    let r' := pullback.snd r (𝟙 _)
    let M : MarkedFamilyIso r' r (empty r') (empty r) :=
      ⟨asIso (pullback.fst r (𝟙 _)), by
        change pullback.fst r (𝟙 _) ≫ r = _
        rw [pullback.condition, Category.comp_id], fun i => Fin.elim0 i⟩
    let _ : Finite (MarkedFamilyIso r' r' (empty r') (empty r')) :=
      (actualForgetOnlyMarkPulledComparison_isIso_iff ground (E F s) h y).mp hd K (𝟙 _)
    exact bad (Finite.of_injective M.automorphismEquiv.symm M.automorphismEquiv.symm.injective)
  · intro hc
    apply (actualForgetOnlyMarkPulledComparison_isIso_iff ground (E F s) h y).mpr
    intro L _ _ f
    let G := (cartesianStableFamily F y).prestable
    let r := pullback.snd (p F s) y
    let M : MarkedFamilyIso r G.projection (empty r) G.marks :=
      ⟨asIso (c F s hs y), pullback.lift_snd _ _ _, fun i => Fin.elim0 i⟩
    let e := M.cartesian f (fun i => Fin.elim0 i) G.section_eq
    let r' := pullback.snd r f
    let q' := pullback.snd G.projection f
    let A := fibreMarks G f
    let B : MarkedFamilyIso r' q' (empty r') A := ⟨e.iso, e.hom_over, fun i => Fin.elim0 i⟩
    let _ : Finite (MarkedFamilyIso q' q' A A) := (cartesianStableFamily F y).stable L f
    exact Finite.of_injective B.automorphismEquiv B.automorphismEquiv.injective

omit [CharZero K] [IsAlgClosed K] in
private theorem unique_component {X Y : Scheme.{0}} {u : X ⟶ Y}
    {w : Spec (CommRingCat.of K) ⟶ Y} {m : Spec (CommRingCat.of K) ⟶ X}
    (L : ActualCanonicalExceptionalLine u w m) [IsClosedImmersion w] (hm : m ≫ u = w)
    (Z : IrreducibleComponent X) (hz : m k₀ ∈ Z.val) :
    Z.val = irreducibleComponent (m k₀) := by
  have hr : Set.range w = {w k₀} :=
    Set.range_eq_singleton fun b => congrArg w (Subsingleton.elim b k₀)
  have he : u (m k₀) = w k₀ :=
    congrArg (fun v : Spec (CommRingCat.of K) ⟶ Y => v k₀) hm
  have hClosed : IsClosed (u ⁻¹' ({u (m k₀)} : Set Y)) := by
    rw [he, ← hr]
    exact w.isClosedEmbedding.isClosed_range.preimage u.continuous
  have hIrr : IsIrreducible (u ⁻¹' ({u (m k₀)} : Set Y)) := by
    rw [he]
    exact L.irreducible
  have hInt : m k₀ ∈ interior (u ⁻¹' ({u (m k₀)} : Set Y)) := by
    rw [he]
    exact L.interiorMark
  have H := (exceptional_is_unique_component u (m k₀) hClosed hIrr hInt).2
  exact (H _ Z.property hz).trans (H _ (irreducibleComponent_mem_irreducibleComponents _)
    mem_irreducibleComponent).symm

set_option maxRecDepth 5600 in
set_option maxHeartbeats 4000000 in
-- Compare the actual projected markings and pullbacks in both classifications.
/-- Both maps select the same unique component through the new mark in
the exceptional case. The other case uses injectivity of both isomorphisms. -/
theorem actualUniversalExpansion_field_relation (a b : ↥(pullback (p F s) y)) :
    d ground F s h y a = d ground F s h y b ↔ c F s hs y a = c F s hs y b := by
  have H := actualUniversalExpansion_field_isIso_iff ground F s hs h y
  rcases actualUniversalExpansionBaseChange_fieldGeometry F s hs y with hi | ⟨⟨J⟩, hC⟩
  · let _ : IsIso (d ground F s h y) := H.mpr hi
    exact (d ground F s h y).homeomorph.injective.eq_iff.trans
      (c F s hs y).homeomorph.injective.eq_iff.symm
  rcases actualForgetOnlyMarkPulledComparison_field_dichotomy ground (E F s) h y with
    hi | ⟨Z, hz, hD⟩
  · let _ : IsIso (c F s hs y) := H.mp hi
    exact (d ground F s h y).homeomorph.injective.eq_iff.trans
      (c F s hs y).homeomorph.injective.eq_iff.symm
  let _ : IsProper (q F) := F.prestable.proper
  let _ : IsProper (pullback.snd (q F) y) := inferInstance
  let _ : IsClosedImmersion (t F s hs y) :=
    isClosedImmersion_of_comp_eq_id (pullback.snd (q F) y) (t F s hs y) (pullback.lift_snd _ _ _)
  have hZ := unique_component J (actualUniversalExpansionBaseChange_mark F s hs y) Z hz
  exact (hD a b).trans (by rw [hZ]; exact (hC a b).symm)

end WP.AlgebraicGeometry.MarkedCurves
