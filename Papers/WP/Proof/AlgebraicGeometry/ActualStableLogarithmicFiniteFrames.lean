import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicLine
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates

/-! Finite affine frames of the original stable marked logarithmic line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] [IsLocallyNoetherian (Spec (CommRingCat.of R))]
  {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.prestable.curve
private abbrev M := actualStableCanonicalLogarithmicLine F

/-- The true logarithmic line has a frame on a genuine affine open
neighborhood of each original curve point. -/
theorem actualStableLogarithmicLine_affineFrame (x : X F) :
    ∃ U : (X F).affineOpens, x ∈ U.val ∧ Nonempty
      ((M F).over U.val ≅ SheafOfModules.unit ((X F).ringCatSheaf.over U.val)) := by
  obtain ⟨V,hx,⟨e⟩⟩ := actualStableCanonicalLogarithmicLine_rankOneFrames F x
  obtain ⟨U,hU,hxU,hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
  exact ⟨⟨U,hU⟩,hxU,⟨actualOpenFrame_restrict hUV (actualOpenFrame_ofScheme e)⟩⟩

/-- A finite family of genuine affine open frames of the original
logarithmic line on its own total scheme. -/
structure ActualStableLogarithmicFiniteFrames where
  size : ℕ
  opens : Fin size → (X F).affineOpens
  covers : (⨆ i, (opens i).val) = ⊤
  frame : ∀ i, (M F).over (opens i).val ≅
    SheafOfModules.unit ((X F).ringCatSheaf.over (opens i).val)

/-- Properness over the original affine base supplies a finite actual
affine frame cover, using only restrictions of the original logarithmic line. -/
def actualStableLogarithmicFiniteFrames : ActualStableLogarithmicFiniteFrames F := by
  classical
  letI : IsProper F.prestable.projection := F.prestable.proper
  letI : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace F.prestable.projection
  let U (x : X F) := Classical.choose (actualStableLogarithmicLine_affineFrame F x)
  have hx (x : X F) : x ∈ (U x).val :=
    (Classical.choose_spec (actualStableLogarithmicLine_affineFrame F x)).1
  let frame (x : X F) := Classical.choice
    (Classical.choose_spec (actualStableLogarithmicLine_affineFrame F x)).2
  have hCover : (univ : Set (X F)) ⊆ ⋃ x : X F, ((U x).val : Set (X F)) :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  have hFinite := isCompact_univ.elim_finite_subcover (fun x : X F => ((U x).val : Set (X F)))
    (fun x => (U x).val.isOpen) hCover
  let T := Classical.choose hFinite
  have hT := Classical.choose_spec hFinite
  let size := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  refine ⟨size, fun i => U (e i).val, ?_, fun i => frame (e i).val⟩
  apply top_unique
  intro x hx'
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hT hx')
  obtain ⟨hiT,hiU⟩ := mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i,hiT⟩,by simpa using hiU⟩

/-- The overlaps of the genuine affine frames are genuine affine opens
of the original separated curve. -/
theorem actualStableLogarithmicFiniteFrames_overlap
    (C : ActualStableLogarithmicFiniteFrames F) (i j : Fin C.size) :
    IsAffineOpen ((C.opens i).val ⊓ (C.opens j).val) := by
  let : IsProper F.prestable.projection := F.prestable.proper
  let : (X F).IsSeparated := ⟨by
    rw [← terminal.comp_from F.prestable.projection]
    infer_instance⟩
  exact (C.opens i).property.inf (C.opens j).property

end WP.AlgebraicGeometry.MarkedCurves
