import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianIrreducibleChowCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteStageProperSurjectiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteJointSurjectiveUniversallyClosed
import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent

/-! Properness of an actual scalar extension descends for a separated
Noetherian model, using the actual finite family of irreducible
components and their Chow modifications. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj (Spec (CommRingCat.of R)))
  (c : Cone D) (q : c.pt ⟶ Spec (CommRingCat.of R)) (hq : ∀ i, c.π.app i ≫ t.app i = q)

include K hq

/-- A separated Noetherian model of a proper scalar extension becomes
proper at a common finite coefficient stage. -/
theorem exists_actualNoetherianFiniteStageProper
    [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]
    [∀ i, QuasiCompact (t.app i)] [CompactSpace ↥c.pt]
    (hc : IsLimit c) {X : Scheme.{0}} [IsNoetherian X]
    (p : X ⟶ Spec (CommRingCat.of R)) [IsSeparated p] [LocallyOfFiniteType p]
    [IsProper (pullback.fst q p)] :
    ∃ i : I, IsProper (pullback.fst (t.app i) p) := by
  classical
  let J := irreducibleComponents X
  let _ : Finite J := finite_irreducibleComponents_of_isNoetherian
  let _ : Fintype J := Fintype.ofFinite J
  let A (j : J) := X.irreducibleComponent j.1 j.2
  let f (j : J) := X.irreducibleComponentι j.1 j.2
  let p' (j : J) := f j ≫ p
  have _ (j : J) : IsClosedImmersion (f j) :=
    inferInstanceAs (IsClosedImmersion (X.irreducibleComponentι j.1 j.2))
  have _ (j : J) : IsNoetherian (A j) := by
    have _ : IsLocallyNoetherian (A j) := LocallyOfFiniteType.isLocallyNoetherian (f j)
    have _ : CompactSpace (A j) := QuasiCompact.compactSpace_of_compactSpace (f j)
    exact {}
  have _ (j : J) : IrreducibleSpace (A j) :=
    inferInstanceAs (IrreducibleSpace (X.irreducibleComponent j.1 j.2))
  have _ (j : J) : IsSeparated (p' j) := inferInstanceAs (IsSeparated (f j ≫ p))
  have _ (j : J) : LocallyOfFiniteType (p' j) :=
    inferInstanceAs (LocallyOfFiniteType (f j ≫ p))
  have start (j : J) : ∃ i : I, IsProper (pullback.fst (t.app i) (p' j)) := by
    let qj := actualScalarChartMap q p (p' j) (f j) rfl
    have _ : IsClosedImmersion qj := MorphismProperty.of_isPullback
      (actualScalarChartMap_isPullback q p (p' j) (f j) rfl).flip inferInstance
    have _ : IsProper (pullback.fst q (p' j)) := by
      rw [← actualScalarChartMap_fst q p (p' j) (f j) rfl]
      exact inferInstanceAs (IsProper (qj ≫ pullback.fst q p))
    obtain ⟨Y, Z, a, b, pZ, ha, haS, hb, hQC, hSep, hUC, h⟩ :=
      exists_actualNoetherianIrreducibleChowCover K R (p' j)
    have _ : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace a
    exact exists_actualFiniteStageProper_of_properSurjectiveOpenCover D t c q hq hc (p' j)
      a b pZ h
  choose i hi using start
  obtain ⟨k, hk⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  let u (j : J) : k ⟶ i j := (hk (Finset.mem_image_of_mem _ (Finset.mem_univ j))).some
  have H (j : J) : IsProper (pullback.fst (t.app k) (p' j)) :=
    MorphismProperty.of_isPullback
      (actualBaseChangedAffineTransitionDiagram_map_isPullback D t (p' j) (u j)) (hi j)
  let g (j : J) := actualScalarChartMap (t.app k) p (p' j) (f j) rfl
  have hg (j : J) : UniversallyClosed (g j ≫ pullback.fst (t.app k) p) := by
    rw [show g j ≫ pullback.fst (t.app k) p = pullback.fst (t.app k) (p' j) from
      actualScalarChartMap_fst (t.app k) p (p' j) (f j) rfl]
    exact (H j).toUniversallyClosed
  have hCover (x : (pullback (C := Scheme) (t.app k) p : Scheme)) : ∃ j y, g j y = x := by
    let z := pullback.snd (t.app k) p x
    have hz : z ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
    obtain ⟨Z, hZ, hzZ⟩ := hz
    let j : J := ⟨Z, hZ⟩
    let y : A j := ⟨z, hzZ⟩
    have h : pullback.snd (t.app k) p x = f j y := rfl
    obtain ⟨v, hv, _⟩ := Scheme.exists_preimage_of_isPullback
      (actualScalarChartMap_isPullback (t.app k) p (p' j) (f j) rfl) x y h
    exact ⟨j, v, hv⟩
  have _ : UniversallyClosed (pullback.fst (t.app k) p) :=
    actualUniversallyClosed_of_finiteJointlySurjective _ g hCover hg
  exact ⟨k, (isProper_iff _).mpr ⟨inferInstance, inferInstance, inferInstance⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
