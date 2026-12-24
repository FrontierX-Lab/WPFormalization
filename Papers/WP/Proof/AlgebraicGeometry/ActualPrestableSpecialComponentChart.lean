import Papers.WP.Proof.AlgebraicGeometry.ActualGenericMapValuationLift
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSmoothFromFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalComponentAmbientPolePoint
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothRelativeDimensionFromFibre
import Papers.WP.Proof.Geometry.ActualPointedPrestableConicBaseChange
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic

/-! Actual one-dimensional standard smooth neighbourhoods at generic points
of the special fibre of a prestable family over an arbitrary local ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open WP.Geometry.Prestable WP.AlgebraicGeometry.MarkedCurves.ActualRelativeCanonicalModuleFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem generalizationOfComponent {X : Scheme.{0}}
    (x : genericPoints ↥X) {y : X} (h : y ⤳ x.val) : y = x.val := by
  have hle : closure ({x.val} : Set X) ⊆ closure ({y} : Set X) :=
    closure_minimal (Set.singleton_subset_iff.mpr
      (specializes_iff_mem_closure.mp h)) isClosed_closure
  have he := (x.property.2 (isGenericPoint_closure (x := y)).isIrreducible hle).antisymm hle
  exact (show IsGenericPoint y (closure ({x.val} : Set X)) from he).eq isGenericPoint_closure

private theorem componentOver {X S : Scheme.{0}} (q : X ⟶ S) (s : S)
    (x : ↥(q.fiber s)) : q (q.fiberι s x) = s := by
  have hx : q.fiberι s x ∈ Set.range (q.fiberι s) := Set.mem_range_self _
  rw [q.range_fiberι] at hx
  exact hx

private theorem componentSmooth {X S : Scheme.{0}} (q : X ⟶ S) [Flat q]
    [LocallyOfFinitePresentation q] (s : S) (x : ↥(q.fiber s))
    (hx : ((q.fiberToSpecResidueField s).stalkMap x).hom.FormallySmooth) :
    q.fiberι s x ∈ q.smoothLocus := by
  let y := q.fiberι s x
  have he : ∃ w : ↥(q.fiber s), q.fiberι s w = y ∧
      ((q.fiberToSpecResidueField s).stalkMap w).hom.FormallySmooth := ⟨x, rfl, hx⟩
  have hy : q y = s := componentOver q s x
  rw [← hy] at he
  obtain ⟨w, hw, hs⟩ := he
  have hw' := (q.fiberι (q y)).isEmbedding.injective (hw.trans (q.fiberι_asFiber y).symm)
  rw [hw'] at hs
  exact mem_smoothLocus_of_mem_residue_fibre_smoothLocus q y hs

variable {V : Type} [CommRing V] [IsLocalRing V]

private theorem genericPrime {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of V))
    (x : genericPoints ↥(q.fiber (closedPoint V))) (A : Type) [CommRing A] [Algebra V A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j] (p : PrimeSpectrum A)
    (hj : j ≫ q = Spec.algebraMap V A) (hp : j p = q.fiberι (closedPoint V) x.val) :
    ((maximalIdeal V).map (algebraMap V A)).IsMinimalPrime p.asIdeal := by
  have hq (r : PrimeSpectrum A) : q (j r) = PrimeSpectrum.comap (algebraMap V A) r := by
    change (j ≫ q) r = _
    rw [hj]
    rfl
  have hpc : PrimeSpectrum.comap (algebraMap V A) p = closedPoint V := by
    rw [← hq, hp, componentOver]
  refine ⟨⟨p.isPrime, Ideal.map_le_iff_le_comap.mpr ?_⟩, ?_⟩
  · exact (congrArg PrimeSpectrum.asIdeal hpc).symm.le
  intro I hi hIp
  let r : PrimeSpectrum A := ⟨I, hi.1⟩
  have hr : q (j r) = closedPoint V := by
    rw [hq]
    apply PrimeSpectrum.ext
    exact le_antisymm (le_maximalIdeal (PrimeSpectrum.comap (algebraMap V A) r).isPrime.ne_top)
      (Ideal.map_le_iff_le_comap.mp hi.2)
  have hmem : j r ∈ Set.range (q.fiberι (closedPoint V)) := by
    rw [q.range_fiberι]
    exact hr
  obtain ⟨z, hz⟩ := hmem
  have hs : z ⤳ x.val := by
    apply (q.fiberι (closedPoint V)).isEmbedding.isInducing.specializes_iff.mp
    rw [hz, ← hp]
    exact ((PrimeSpectrum.le_iff_specializes r p).mp hIp).map j.continuous
  have he : r = p := j.isEmbedding.injective
    (hz.symm.trans ((congrArg (q.fiberι (closedPoint V))
      (generalizationOfComponent x hs)).trans hp.symm))
  exact (congrArg PrimeSpectrum.asIdeal he.symm).le

set_option maxHeartbeats 1400000 in
-- Use the actual affine transport of standard smoothness and the literal base map.
private theorem standardAffineAtClosed {Y : Scheme.{0}} (p : Y ⟶ Spec (CommRingCat.of V))
    [SmoothOfRelativeDimension 1 p] (y : Y) (hy : p y = closedPoint V) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra V A) (j : Spec (CommRingCat.of A) ⟶ Y)
      (z : PrimeSpectrum A), IsOpenImmersion j ∧ j z = y ∧ j ≫ p = Spec.algebraMap V A ∧
        Algebra.IsStandardSmoothOfRelativeDimension 1 V A := by
  obtain ⟨U, _, W, hW, hmem, hle, hStd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := p) y
  have hU : U = ⊤ := (closedPoint_mem_iff U).mp (hy ▸ (show p y ∈ U from hle hmem))
  subst U
  let A : CommRingCat := Γ(Y, W)
  let a := WP.AlgebraicGeometry.CurveGenus.affineGroundConstants p W
  let : Algebra V A := a.hom.toAlgebra
  have hx : y ∈ Set.range hW.fromSpec := by rwa [IsAffineOpen.range_fromSpec]
  obtain ⟨z, hz⟩ := hx
  refine ⟨A, inferInstance, inferInstance, hW.fromSpec, z, inferInstance, hz, ?_, ?_⟩
  · change hW.fromSpec ≫ p = Spec.map (WP.AlgebraicGeometry.CurveGenus.affineGroundConstants p W)
    rw [← specPreimage_affineGroundConstants (p := p) hW, Spec.map_preimage]
  · apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp
    exact (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 1)).right
      (p.appLE ⊤ W hle).hom (Scheme.ΓSpecIso (CommRingCat.of V)).symm.commRingCatIsoToRingEquiv
      hStd

set_option maxHeartbeats 1800000 in
-- The two orders of the actual fibre product are related by its symmetry isomorphism.
/-- The original generic point is represented by a prime minimal over the extended
maximal ideal on a genuine standard smooth affine open of the relative curve. -/
theorem actualPrestable_specialComponent_standardChart {g n : ℕ}
    (F : PointedPrestableFamily (Spec (CommRingCat.of V)) g n)
    (x : genericPoints ↥(F.projection.fiber (closedPoint V))) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra V A)
      (j : Spec (CommRingCat.of A) ⟶ F.curve) (p : PrimeSpectrum A),
      IsOpenImmersion j ∧ j p = F.projection.fiberι (closedPoint V) x.val ∧
      j ≫ F.projection = Spec.algebraMap V A ∧
      Algebra.IsStandardSmoothOfRelativeDimension 1 V A ∧
      ((maximalIdeal V).map (algebraMap V A)).IsMinimalPrime p.asIdeal := by
  let S := Spec (CommRingCat.of V)
  let s := closedPoint V
  let q := F.projection
  let i := S.fromSpecResidueField s
  let r := q.fiberToSpecResidueField s
  let : Flat q := F.flat
  let : LocallyOfFinitePresentation q := F.lfp
  let : LocallyOfFinitePresentation r := MorphismProperty.pullback_snd q i inferInstance
  have hn : AtWorstNodal r := (F.geometricFibres (S.residueField s) i).nodal
  have h₀ := actualNodal_componentGenericPoint_smoothAt r hn x.property isGenericPoint_closure
  have hs := componentSmooth q s x.val
    (actualNodal_componentGenericPoint_mem_smoothLocus r hn x.property isGenericPoint_closure)
  let e := pullbackSymmetry q i
  have he : e.hom ≫ pullback.fst i q = r := pullbackSymmetry_hom_comp_fst _ _
  have hx : pullback.snd i q (e.hom x.val) = q.fiberι s x.val := by
    change (e.hom ≫ pullback.snd i q) x.val = _
    rw [show e.hom ≫ pullback.snd i q = pullback.fst q i from pullbackSymmetry_hom_comp_snd _ _]
    rfl
  obtain ⟨U, f, z, hz, hf, hd⟩ := actualSmoothRelativeDimensionOne_neighbourhood_of_fibre
    q i _ _ hx hs (smoothAt_transport e _ he h₀)
  have hbase : (f ≫ q) z = closedPoint V := by
    rw [Scheme.Hom.comp_apply, hz, componentOver]
  obtain ⟨A, hA, a, u, p, hu, hp, hq, hStd⟩ := standardAffineAtClosed (f ≫ q) z hbase
  have hp' : (u ≫ f) p = q.fiberι s x.val := by rw [Scheme.Hom.comp_apply, hp, hz]
  have hq' : (u ≫ f) ≫ q = Spec.algebraMap V A := by rwa [Category.assoc]
  exact ⟨A, hA, a, u ≫ f, p, inferInstance, hp', hq', hStd, genericPrime q x A _ p hq' hp'⟩

private theorem valueUnit {B : Type} [CommRing B] [IsLocalRing B] {X : Scheme.{0}}
    (u : Spec (CommRingCat.of B) ⟶ X) {U : X.Opens} (t : Γ(X, U))
    (ht : u (closedPoint B) ∈ X.basicOpen t) :
    ∃ h : u ⁻¹ᵁ U = ⊤, IsUnit (affineTargetSectionMap u h t) := by
  have h := Scheme.preimage_eq_top_of_closedPoint_mem u (X.basicOpen_le t ht)
  refine ⟨h, notMem_maximalIdeal.mp ?_⟩
  change closedPoint B ∈ PrimeSpectrum.basicOpen
    ((Scheme.ΓSpecIso (CommRingCat.of B)).hom (u.appLE U ⊤ h.symm.le t))
  rw [← basicOpen_eq_of_affine', Scheme.basicOpen_appLE]
  exact ⟨trivial, ht⟩

set_option maxHeartbeats 1500000 in
-- Keep the actual open, its localization and the selected section over the same closed point.
/-- Localization at a generic point of the original special fibre retains
the chosen nonzero coefficient as a unit at the actual local centre. -/
theorem actualPrestable_specialComponent_localCentre
    {g n : ℕ} (X : PointedPrestableFamily (Spec (CommRingCat.of V)) g n)
    (x : genericPoints ↥(X.projection.fiber (closedPoint V))) {U : X.curve.Opens}
    (s : Γ(X.curve, U)) (hs : X.projection.fiberι (closedPoint V) x.val ∈ X.curve.basicOpen s) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra V A)
      (j : Spec (CommRingCat.of A) ⟶ X.curve) (p : PrimeSpectrum A),
      IsOpenImmersion j ∧ j ≫ X.projection = Spec.algebraMap V A ∧
      Algebra.IsStandardSmoothOfRelativeDimension 1 V A ∧
      ((maximalIdeal V).map (algebraMap V A)).IsMinimalPrime p.asIdeal ∧
      let B := Localization.AtPrime p.asIdeal
      let b := Spec.algebraMap A B ≫ j
      b (closedPoint B) = X.projection.fiberι (closedPoint V) x.val ∧
      b ≫ X.projection = Spec.algebraMap V B ∧ IsLocalHom (algebraMap V B) ∧
      IsPreimmersion b ∧ Flat b ∧
      (∃ h : b ⁻¹ᵁ U = ⊤, IsUnit (affineTargetSectionMap b h s)) := by
  obtain ⟨A, hA, a, j, p, hj, hp, hq, hStd, hmin⟩ :=
    actualPrestable_specialComponent_standardChart X x
  let : IsOpenImmersion j := hj
  refine ⟨A, hA, a, j, p, hj, hq, hStd, hmin, ?_⟩
  intro B b
  have hx : Spec.algebraMap A B (closedPoint B) = p := by
    apply PrimeSpectrum.ext
    exact IsLocalization.AtPrime.under_maximalIdeal B p.asIdeal
  have hpoint : b (closedPoint B) = X.projection.fiberι (closedPoint V) x.val := by
    change j (Spec.algebraMap A B (closedPoint B)) = _
    rw [hx, hp]
  have hbase : b ≫ X.projection = Spec.algebraMap V B := by
    rw [show b = Spec.algebraMap A B ≫ j from rfl, Category.assoc, hq,
      actualSpecAlgebraMap_scalarTower]
  have hl : IsLocalHom (algebraMap V B) := by
    apply (isLocalHom_iff_comap_closedPoint _).mpr
    change Spec.algebraMap V B (closedPoint B) = closedPoint V
    rw [← hbase, Scheme.Hom.comp_apply, hpoint]
    have h : X.projection.fiberι (closedPoint V) x.val ∈
        Set.range (X.projection.fiberι (closedPoint V)) := Set.mem_range_self _
    rw [X.projection.range_fiberι] at h
    exact h
  let : IsPreimmersion (Spec.algebraMap A B) :=
    IsPreimmersion.of_isLocalization p.asIdeal.primeCompl
  let : Flat (Spec.algebraMap A B) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      ((RingHom.flat_algebraMap_iff (R := A) (S := B)).mpr
        (IsLocalization.flat B p.asIdeal.primeCompl))
  exact ⟨hpoint, hbase, hl, inferInstance, inferInstance, valueUnit b s (hpoint.symm ▸ hs)⟩

end WP.AlgebraicGeometry.MarkedCurves
