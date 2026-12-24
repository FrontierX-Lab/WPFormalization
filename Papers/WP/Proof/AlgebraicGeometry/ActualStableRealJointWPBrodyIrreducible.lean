import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyPointed

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

theorem single_component {X : Scheme.{0}} [PreconnectedSpace X]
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

theorem geometric_irreducible (A : PointedPrestableFamily k₀ g n)
    [SmoothOfRelativeDimension 1 A.projection] (K : Type) [Field K] [IsAlgClosed K]
    (y : pt K ⟶ k₀) : IrreducibleSpace ↥(pullback A.projection y) := by
  let : CharZero K := actualPointedPrestableGeometricFibre_charZero y (Spec.algebraMap ℚ ℂ)
  let : IsReduced (pullback A.projection y) := actualPointedPrestableGeometricFibre_isReduced A y
  let : IsNoetherian (pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_isNoetherian A y
  let : ConnectedSpace ↥(pullback A.projection y) :=
    actualPointedPrestableGeometricFibre_connectedSpace A y
  let q := pullback.snd A.projection y
  let : IsProper q := (A.geometricFibres K y).proper
  have hs : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.pullback_snd _ _ (inferInstanceAs (SmoothOfRelativeDimension 1
      A.projection))
  obtain ⟨d, ⟨e⟩⟩ := exists_actualPointedPrestableGeometricFibre_componentEnumeration A y
  refine single_component e (fun j k hjk => Set.disjoint_left.mpr ?_)
  intro x hx hy
  have h := actualDistinctCurveComponents_inter_subset_singular q e j k hjk ⟨hx, hy⟩
  rw [actualNodalSingularι_range] at h
  change ¬SmoothAt q x at h
  exact h ⟨_, 𝟙 _, inferInstance, x, rfl, by rw [Category.id_comp]; exact hs⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
