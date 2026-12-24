import Papers.WP.Proof.AlgebraicGeometry.ActualPencilMarkedFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodalOpen

/-! The open of smooth disjoint markings and nodal geometric fibres. -/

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


instance familyProper : IsProper (family m r) := family_proper m r
instance familyFlat : Flat (family m r) := family_flat m r

instance parameter_noetherian : IsLocallyNoetherian (Spec (CommRingCat.of (param m r))) := by
  let _ : LocallyOfFiniteType (Spec.algebraMap ℂ (param m r)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr (param_finiteType m r))
  exact LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap ℂ (param m r))

def nodalBase : (Spec (CommRingCat.of (param m r))).Opens :=
  actualProperFibreContainedOpen (family m r) (nodalChartLocus (family m r))

def pointedOpen : (D).base.Opens :=
  good m r n ⊓ (D).down ⁻¹ᵁ nodalBase m r

namespace Pointed

local notation "W" => pointedOpen m r n

abbrev total := pullback (W).ι (D).projection

abbrev proj : total m r n ⟶ (W).toScheme := pullback.fst _ _

def mark (j : Fin n) : (W).toScheme ⟶ total m r n :=
  actualScalarSection _ (D).projection ((D).mark j) ((D).mark_section j)

theorem section_eq (i : Fin n) : mark m r n i ≫ proj m r n = 𝟙 _ :=
  actualScalarSection_fst _ _ _ _

theorem disjoint : Pairwise fun i j => Disjoint (Set.range (mark m r n i))
    (Set.range (mark m r n j)) :=
  scalar_disjoint (D).mark (D).mark_section (W).ι fun x => x.property.1

def smooth (i : Fin n) : SmoothSectionNeighbourhood (proj m r n) (mark m r n i) :=
  scalar_smooth (D).mark (D).mark_section (W).ι (fun x => x.property.1) i

instance proper : IsProper (proj m r n) :=
  MorphismProperty.pullback_fst _ _ (ordered_proper m r n)

instance flat : Flat (proj m r n) := MorphismProperty.pullback_fst _ _ (ordered_flat m r n)

instance lfp : LocallyOfFinitePresentation (proj m r n) :=
  MorphismProperty.pullback_fst _ _ (ordered_lfp m r n)

abbrev down := (W).ι ≫ (D).down

abbrev toModel := pullback.snd (W).ι (D).projection ≫ pullback.fst (family m r) (D).down

theorem model_square : IsPullback (toModel m r n) (proj m r n) (family m r) (down m r n) :=
  (IsPullback.of_hasPullback (W).ι (D).projection).flip.paste_horiz
    (IsPullback.of_hasPullback (family m r) (D).down)

theorem nodal : HasActualNodalFieldFibres (proj m r n) := by
  intro L _ y
  let t := y ≫ down m r n
  have H := (IsPullback.of_hasPullback (proj m r n) y).paste_horiz (model_square m r n)
  have hn := nodal_on_open (family m r) t (fun z => (y z).property.2) L (𝟙 _)
  have h : AtWorstNodal (pullback.snd (family m r) t) := by
    let e := pullback.fst (pullback.snd (family m r) t) (𝟙 _)
    let _ : IsIso e := inferInstanceAs (IsIso (pullback.fst _ (𝟙 _)))
    have he : e ≫ pullback.snd (family m r) t =
        pullback.snd (pullback.snd (family m r) t) (𝟙 _) :=
      pullback.condition.trans (Category.comp_id _)
    exact atWorstNodal_transport (asIso e) _ he hn
  exact atWorstNodal_transport H.isoPullback.symm _ H.isoPullback_inv_snd h

end Pointed

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
