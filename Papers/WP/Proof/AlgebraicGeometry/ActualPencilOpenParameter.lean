import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGoodSections

/-! A finite type parameter space with smooth ordered disjoint sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {S X Y : Scheme.{0}} {p : X ⟶ S} {n : ℕ}

open WP.Geometry.Prestable
variable (m r n : ℕ)
local notation "U" => Spec (CommRingCat.of ℂ)
local notation "D" => ordered m r n


def orderedMap : (D).base ⟶ U := (D).down ≫ Spec.algebraMap ℂ (param m r)

theorem ordered_type : LocallyOfFiniteType (orderedMap m r n) := by
  let _ := (D).proper
  let _ : LocallyOfFiniteType (Spec.algebraMap ℂ (param m r)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (param_finiteType m r))
  unfold orderedMap
  infer_instance

instance ordered_noetherian : IsLocallyNoetherian (D).base := by
  let _ := ordered_type m r n
  exact LocallyOfFiniteType.isLocallyNoetherian (orderedMap m r n)

instance ordered_proper : IsProper (D).projection :=
  MorphismProperty.pullback_snd _ _ (family_proper m r)

instance ordered_flat : Flat (D).projection :=
  MorphismProperty.pullback_snd _ _ (family_flat m r)

instance ordered_lfp : LocallyOfFinitePresentation (D).projection := by
  infer_instance

def good : (D).base.Opens :=
  actualSmoothDisjointMarksOpen (D).projection (D).mark (D).mark_section

namespace Good

abbrev total := pullback (good m r n).ι (D).projection

abbrev proj : total m r n ⟶ (good m r n).toScheme := pullback.fst _ _

def mark (j : Fin n) : (good m r n).toScheme ⟶ total m r n :=
  actualScalarSection _ (D).projection ((D).mark j) ((D).mark_section j)

theorem section_eq (i : Fin n) : mark m r n i ≫ proj m r n = 𝟙 _ :=
  actualScalarSection_fst _ _ _ _

theorem disjoint : Pairwise fun i j => Disjoint (Set.range (mark m r n i))
    (Set.range (mark m r n j)) :=
  scalar_disjoint (D).mark (D).mark_section (good m r n).ι fun x => x.property

def smooth (i : Fin n) : SmoothSectionNeighbourhood (proj m r n) (mark m r n i) :=
  scalar_smooth (D).mark (D).mark_section (good m r n).ι (fun x => x.property) i

theorem proper : IsProper (proj m r n) :=
  MorphismProperty.pullback_fst _ _ (ordered_proper m r n)

theorem flat : Flat (proj m r n) := MorphismProperty.pullback_fst _ _ (ordered_flat m r n)

theorem lfp : LocallyOfFinitePresentation (proj m r n) :=
  MorphismProperty.pullback_fst _ _ (ordered_lfp m r n)

end Good

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
