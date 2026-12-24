import Papers.WP.Proof.AlgebraicGeometry.ActualStableIrreducibleMarkedDiagonal
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentExistsSpecialPoint

/-! The smooth substack of original genus-zero and genus-one families has proper diagonal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {S : Scheme.{0}} {g m : ℕ} (p : S ⟶ ground)

private theorem irreducible_of_disjoint_components {X : Scheme.{0}} [PreconnectedSpace X]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
    (hd : ∀ j k, j ≠ k → Disjoint (e j).val (e k).val) : IrreducibleSpace ↥X := by
  classical
  let C : Set X := ⋃ k : {k : Fin (n + 1) // 0 ≠ k}, (e k).val
  have hC : IsClosed C :=
    isClosed_iUnion_of_finite fun k => isClosed_of_mem_irreducibleComponents _ (e k).property
  have he : C = (e 0).valᶜ := by
    ext x
    simp only [C, Set.mem_iUnion, Set.mem_compl_iff, Subtype.exists]
    constructor
    · rintro ⟨k, hk, hxk⟩ hx
      exact Set.disjoint_left.mp (hd 0 k hk) hx hxk
    · intro hx
      have hAll : x ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
      obtain ⟨Z, hZ, hxZ⟩ := hAll
      obtain ⟨k, hk⟩ := e.surjective ⟨Z, hZ⟩
      have hMem : x ∈ (e k).val := by rwa [hk]
      exact ⟨k, fun h => hx (h.symm ▸ hMem), hMem⟩
  rw [he] at hC
  have hWhole := IsClopen.eq_univ
    ⟨isClosed_of_mem_irreducibleComponents _ (e 0).property, isClosed_compl_iff.mp hC⟩
    (e 0).property.1.nonempty
  have hIrr : IsIrreducible (Set.univ : Set X) := hWhole ▸ (e 0).property.1
  exact (irreducibleSpace_def X).mpr hIrr

include p in
/-- Smoothness excludes every intersection of distinct components on the original
geometric fibres, which are connected. -/
theorem actualMarkedIrreducibleFibres_of_smooth (F : StableMarkedCurveFamily S g m)
    [SmoothOfRelativeDimension 1 F.prestable.projection] : ActualMarkedIrreducibleFibres F := by
  intro K hK hAlg y
  let A := F.prestable
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y (p ≫ Spec.algebraMap ℚ ℂ)
  let : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let : ConnectedSpace ↥(pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace A y
  let q := pullback.snd A.projection y
  let : IsProper q := (A.geometricFibres K y).proper
  have hs : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (SmoothOfRelativeDimension 1
      F.prestable.projection))
  obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration A y
  refine irreducible_of_disjoint_components e (fun j k hjk => Set.disjoint_left.mpr ?_)
  intro x hx hy
  have h := actualDistinctCurveComponents_inter_subset_singular q e j k hjk ⟨hx, hy⟩
  rw [actualNodalSingularι_range] at h
  change ¬SmoothAt q x at h
  exact h ⟨_, 𝟙 _, inferInstance, x, rfl, by rw [Category.id_comp]; exact hs⟩

include p in
/-- On smooth genus-zero curves with any number of marks in the stable range
the entire diagonal is a closed immersion. -/
theorem exists_actualStableSmoothGenusZeroDiagonal (hm : 3 ≤ m)
    (F G : StableMarkedCurveFamily S 0 m)
    [SmoothOfRelativeDimension 1 F.prestable.projection]
    [SmoothOfRelativeDimension 1 G.prestable.projection] :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsClosedImmersion Y.hom ∧ IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom :=
  exists_actualStableGenusZeroIrreducibleDiagonal p hm F G
    (actualMarkedIrreducibleFibres_of_smooth p F) (actualMarkedIrreducibleFibres_of_smooth p G)

include p in
/-- Smooth positive-marked genus-one curves have finite proper diagonal. -/
theorem exists_actualStableSmoothGenusOneDiagonal (hm : 1 ≤ m)
    (F G : StableMarkedCurveFamily S 1 m)
    [SmoothOfRelativeDimension 1 F.prestable.projection]
    [SmoothOfRelativeDimension 1 G.prestable.projection] :
    ∃ Y : Over S, Nonempty ((actualStableMarkedIsomorphismFppfSheaf F G).obj.RepresentableBy Y) ∧
      IsProper Y.hom ∧ IsFinite Y.hom ∧ FormallyUnramified Y.hom :=
  exists_actualStableGenusOneIrreducibleDiagonal p hm F G
    (actualMarkedIrreducibleFibres_of_smooth p F) (actualMarkedIrreducibleFibres_of_smooth p G)

end WP.AlgebraicGeometry.MarkedCurves
