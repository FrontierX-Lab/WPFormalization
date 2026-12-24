import Papers.WP.Proof.AlgebraicGeometry.ActualSectionExpansionContraction

/-! Stability of the node expansion retaining the old labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

namespace SectionExpansion

variable {S : Scheme.{0}} {g n : ℕ} (D : SectionExpansion S g n)
variable [IsLocallyNoetherian S] [S.IsSeparated]

attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.flat
  PointedPrestableFamily.lfp PointedPrestableFamily.connected
attribute [local instance] originalNoeth originalSeparated

variable {K : Type} [Field K] (t : Spec (CommRingCat.of K) ⟶ S)
local notation "o" => IsLocalRing.closedPoint K

theorem finite_automorphisms [IsAlgClosed K] (hD : HasFiniteGeometricAutomorphisms D.F)
    (v : Fin (n + 1) → (Spec (CommRingCat.of K) ⟶ pullback D.projection t))
    (hv : ∀ i : Fin n, v i.castSucc ≫ D.con t = fibreMarks D.F t i)
    (hs : v (Fin.last n) = D.added t) :
    Finite (MarkedFamilyIso (D.expanded t) (D.expanded t) v v) := by
  let _ : IsReduced (pullback D.projection t) :=
    GeometricallyReduced.geometrically_isReduced t _ _ (.of_hasPullback _ _)
  have hp : D.con t ≫ D.original t = D.expanded t := actualContractionBaseChange_snd _ _ _
  let _ : IsProper (D.con t ≫ D.original t) := by rw [hp]; infer_instance
  have hg := actualCanonicalMarkedContraction_fieldGeometry _ _ D.section_eq D.mark
    D.contracts t (D.section_chart t)
  let _ := hD K t
  rw [← hp]
  refine descend_finite (D.con t) (D.original t) (D.added t)
    (D.quotient t) (D.app_iso t) ?_ ?_ _ v hv hs
  · intro e x y h
    rcases hg with hInj | hLine
    · rw [hInj h]
    let L : ActualCanonicalExceptionalLine (D.con t) (D.old t) (D.added t) :=
      Classical.choice hLine
    let a := Scheme.homeoOfIso e.iso
    have he : a (D.added t o) = D.added t o :=
      congrArg (fun w : Spec (CommRingCat.of K) ⟶ pullback D.projection t => w o) (e.marks 0)
    have hz : D.con t (D.added t o) = D.old t o := by
      rw [← Scheme.Hom.comp_apply, D.con_mark]
    have ht : D.old t ≫ D.original t = 𝟙 _ := pullback.lift_snd _ _ _
    let _ := isClosedImmersion_of_comp_eq_id (D.original t) (D.old t) ht
    let W := (D.con t) ⁻¹' {D.con t (D.added t o)}
    have hW : W = (D.con t) ⁻¹' {D.old t o} :=
      congrArg (fun z => (D.con t) ⁻¹' ({z} : Set _)) hz
    apply actualMarkedHomeomorph_preserves_contractionFibres (D.con t) (D.added t o) a he
      _ _ _ _ x y h
    · change IsClosed W
      rw [hW, ← Set.range_eq_singleton (fun y => congrArg (D.old t) (Subsingleton.elim y o))]
      exact (D.old t).isClosedEmbedding.isClosed_range.preimage (D.con t).continuous
    · exact (show IsIrreducible W from hW.symm ▸ L.irreducible)
    · exact (show D.added t o ∈ interior W from hW.symm ▸ L.interiorMark)
    · exact (show Set.InjOn (D.con t) Wᶜ from hW.symm ▸ D.off_inj t)
  · intro e he
    rcases hg with hInj | hLine
    · exact actualContraction_rigid_of_injective (D.con t) (D.original t) hInj e.iso he
    let L : ActualCanonicalExceptionalLine (D.con t) (D.old t) (D.added t) :=
      Classical.choice hLine
    let _ := D.off_iso t
    have hr : Set.range (D.old t) = {D.old t o} :=
      Set.range_eq_singleton (fun y => congrArg (D.old t) (Subsingleton.elim y o))
    apply actualContraction_rigid_of_exceptionalProjectiveLine (D.con t) (D.original t)
      (D.old t) (pullback.lift_snd _ _ _) L.cartesian L.r L.hr e.iso he
    · rw [L.mark]
      exact e.marks 0
    · change _ ∈ closure ((D.con t) ⁻¹' (Set.range (D.old t))ᶜ)
      rw [hr]; exact L.zeroAttachment
    · change _ ∈ closure ((D.con t) ⁻¹' (Set.range (D.old t))ᶜ)
      rw [hr]; exact L.infinityAttachment

end SectionExpansion

end WP.AlgebraicGeometry.MarkedCurves
