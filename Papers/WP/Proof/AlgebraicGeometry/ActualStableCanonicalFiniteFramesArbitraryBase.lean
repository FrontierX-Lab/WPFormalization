import Papers.WP.Proof.AlgebraicGeometry.ActualStableCanonicalLogarithmicArbitraryBase

/-! Finite affine frames of the original unmarked relative canonical line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Set

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)

private abbrev X := F.prestable.curve
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

/-- Finite original affine opens and rank-one frames of the actual
unmarked relative canonical line. -/
structure ActualStableCanonicalFiniteFramesArbitraryBase where
  size : ℕ
  opens : Fin size → (X F).affineOpens
  covers : (⨆ i, (opens i).val) = ⊤
  frame : ∀ i, (L F).over (opens i).val ≅
    SheafOfModules.unit ((X F).ringCatSheaf.over (opens i).val)

/-- The original proper family provides finite original affine frames
of its unmarked canonical line over an arbitrary affine base. -/
def actualStableCanonicalFiniteFrames_arbitraryBase :
    ActualStableCanonicalFiniteFramesArbitraryBase F := by
  classical
  have hLocal (x : X F) : ∃ U : (X F).affineOpens, x ∈ U.val ∧ Nonempty
      ((L F).over U.val ≅ SheafOfModules.unit ((X F).ringCatSheaf.over U.val)) := by
    obtain ⟨V, hx, ⟨e⟩⟩ := actualStableCanonicalModuleLine_rankOneFrames_arbitraryBase F x
    obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := V) hx
    exact ⟨⟨U, hU⟩, hxU, ⟨actualOpenFrame_restrict hUV (actualOpenFrame_ofScheme e)⟩⟩
  choose U hx frame using hLocal
  let _ : IsProper F.prestable.projection := F.prestable.proper
  let _ : CompactSpace (X F) := QuasiCompact.compactSpace_of_compactSpace F.prestable.projection
  have hCover : (univ : Set (X F)) ⊆ ⋃ x : X F, ((U x).val : Set (X F)) :=
    fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  have hFinite := isCompact_univ.elim_finite_subcover
    (fun x : X F => ((U x).val : Set (X F))) (fun x => (U x).val.isOpen) hCover
  let T := hFinite.choose
  have hT := hFinite.choose_spec
  let e := (Fintype.equivFin ↥T).symm
  refine ⟨Fintype.card ↥T, fun i => U (e i).val, ?_, fun i => (frame (e i).val).some⟩
  apply top_unique
  intro x hx'
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hx')
  obtain ⟨hiT, hiU⟩ := mem_iUnion.mp hi
  exact Opens.mem_iSup.mpr ⟨e.symm ⟨i, hiT⟩, by simpa using hiU⟩

end WP.AlgebraicGeometry.MarkedCurves
