import Papers.WP.Proof.Geometry.ActualConvexBoundaryPrimitiveClasses
import Mathlib.Data.Set.Card

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open Axial Axial.Classification Axial.Uniqueness Axial.Periods PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

lemma finite_boundary_classes (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    Finite (BoundaryPrimitiveClass Γ C) := by
  have := finite_boundary_components Γ C hInv hc hgeo hQ
  exact Finite.of_equiv _ (boundaryComponentsEquivPrimitive Γ C hInv hc hgeo hQ)

/-- The finite catalog contains precisely the original primitive boundary classes. -/
def compactBoundaryCatalog (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    Finset (Classes.Primitive Γ) := by
  classical
  letI : Finite ↥{c : Classes.Primitive Γ |
      Classes.trace Γ c ⊆ frontier (imageDomain Γ C)} :=
    finite_boundary_classes Γ C hInv hc hgeo hQ
  exact (Set.toFinite {c : Classes.Primitive Γ |
    Classes.trace Γ c ⊆ frontier (imageDomain Γ C)}).toFinset

@[simp] theorem mem_compactBoundaryCatalog (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) (c : Classes.Primitive Γ) :
    c ∈ compactBoundaryCatalog Γ C hInv hc hgeo hQ ↔
      Classes.trace Γ c ⊆ frontier (imageDomain Γ C) := by
  classical
  simp only [compactBoundaryCatalog, Set.Finite.mem_toFinset, mem_ofPred_eq]

theorem card_compactBoundaryCatalog (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C)) :
    (compactBoundaryCatalog Γ C hInv hc hgeo hQ).card =
      Nat.card (ConnectedComponents (boundary Γ C)) := by
  classical
  have := finite_boundary_classes Γ C hInv hc hgeo hQ
  let _ : Fintype ↥{c : Classes.Primitive Γ |
      Classes.trace Γ c ⊆ frontier (imageDomain Γ C)} :=
    Fintype.ofFinite (BoundaryPrimitiveClass Γ C)
  rw [compactBoundaryCatalog, Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (boundaryComponentsEquivPrimitive Γ C hInv hc hgeo hQ)).symm

theorem compactBoundaryCatalog_empty_of_boundary_empty (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) (he : boundary Γ C = ∅) :
    compactBoundaryCatalog Γ C hInv hc hgeo hQ = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc'
  let d : BoundaryPrimitiveClass Γ C :=
    ⟨c, (mem_compactBoundaryCatalog Γ C hInv hc hgeo hQ c).mp hc'⟩
  have hp := (boundaryClassPoint Γ C hInv hc d).property
  exact (Set.eq_empty_iff_forall_notMem.mp he) _ hp

theorem compactBoundaryCatalog_empty_of_trivial (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hgeo : LocallyGeodesicBoundary C)
    (hQ : IsCompact (imageDomain Γ C)) [Subsingleton Γ] :
    compactBoundaryCatalog Γ C hInv hc hgeo hQ = ∅ := by
  have := classes_isEmpty_of_subsingleton Γ
  exact Finset.eq_empty_of_isEmpty _

/-- The actual boundary parametrization has the original primitive class length as period. -/
theorem boundary_class_least_period (c : Classes.Primitive Γ) :
    IsLeast {q : ℝ | 0 < q ∧ Function.Periodic
      (OrbitSurface.projection Γ ∘ conjugateAxis (classAxisFrame Γ c)) q}
      (Classes.length Γ c) := by
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  have hd : u.deck = deckEquiv Γ γ := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have hh := representedAxis_hyperbolic Γ u γ hd
  have hpγ : ∀ η : Γ, ∀ m : ℕ, 2 ≤ m → η ^ m ≠ γ := by
    intro η m hm he
    apply u.primitive (deckEquiv Γ η) m hm
    rw [← map_pow, he, ← hd]
  apply primitive_period_isLeast Γ γ _ (isometry_conjugateAxis _) _
    (Classes.length_pos Γ c) _ hpγ
  intro t
  have h := hyperbolicAxis_translates γ hh t
  have hl := representedAxis_period_eq Γ u γ hd
  rw [← hl] at h
  exact h

/-- Each catalog class has an embedded genuine boundary circle with the exact original length. -/
theorem boundary_class_circle (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (c : BoundaryPrimitiveClass Γ C) :
    ∃ e : AddCircle (Classes.length Γ c.val) ≃ₜ
      boundaryLineTrace Γ C hInv hc (classAxisFrame Γ c.val),
      ∀ t : ℝ, (e (t : AddCircle (Classes.length Γ c.val))).val.val.val =
        OrbitSurface.projection Γ (conjugateAxis (classAxisFrame Γ c.val) t) := by
  obtain ⟨q, hq, hgen, e, he⟩ := exists_boundary_circle_homeomorph Γ C hInv hc hgeo hQ
    (classAxisFrame Γ c.val) (boundary_class_frame_subset Γ C hInv c)
  have hl := boundary_class_least_period Γ c.val
  have hqper := projected_periodic_of_mem_shifts Γ (conjugateAxis (classAxisFrame Γ c.val))
    (show q ∈ shifts Γ _ from hgen.symm ▸ AddSubgroup.mem_zmultiples q)
  have hLq : Classes.length Γ c.val ≤ q := hl.2 ⟨hq, hqper⟩
  have hLshift := (periodic_iff_mem_shifts Γ _ (isometry_conjugateAxis _).continuous _).mp hl.1.2
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hgen ▸ hLshift)
  have hn' : (n : ℝ) * q = Classes.length Γ c.val := by simpa only [zsmul_eq_mul] using hn
  have hnpos : (0 : ℝ) < n := by nlinarith only [hn', hq, hl.1.1]
  have hnreal : (1 : ℝ) ≤ n := by
    have : (1 : ℤ) ≤ n := by exact_mod_cast hnpos
    exact_mod_cast this
  have hqL : q ≤ Classes.length Γ c.val := by nlinarith only [hn', hq, hnreal]
  have heq : q = Classes.length Γ c.val := le_antisymm hqL hLq
  subst q
  exact ⟨e, he⟩

/-- This catalog uses the very same actual primitive geometry, with its original trace. -/
theorem compactPrimitiveGeometry_boundary_catalog (C : Set ℍ) (hInv : Invariant Γ C)
    (hc : IsClosed C) (hconv : GeodesicallyConvex C) (hI : (interior C).Nonempty)
    (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))
    (c : Classes.Primitive Γ) :
    c ∈ compactBoundaryCatalog Γ C hInv hc hgeo hQ ↔
      (primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ).trace c ⊆ boundary Γ C := by
  rw [mem_compactBoundaryCatalog]
  have he := compactPrimitiveGeometry_trace Γ C hInv hc hconv hI hgeo hQ c
  rw [← he]
  exact image_subset_iff

end WP.Geometry.HyperbolicModel.ConvexDomain
