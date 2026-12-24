import Papers.WP.Proof.AlgebraicGeometry.PointedPrestableCartesian
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! Finiteness of the geometric marked automorphism groups descends along
an actual surjective locally finite type map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Every algebraically closed field-valued point lifts over the same
field through a surjective locally finite type map of schemes. -/
theorem exists_geometricPoint_lift {S T : Scheme.{0}} (u : T ⟶ S)
    [Surjective u] [LocallyOfFiniteType u] (K : Type) [Field K] [IsAlgClosed K]
    (y : Spec (CommRingCat.of K) ⟶ S) :
    ∃ z : Spec (CommRingCat.of K) ⟶ T, z ≫ u = y := by
  let q := pullback.snd u y
  obtain ⟨x, _⟩ := q.surjective (IsLocalRing.closedPoint K)
  let : Nonempty ↥(pullback u y) := ⟨x⟩
  let : JacobsonSpace ↥(pullback u y) := LocallyOfFiniteType.jacobsonSpace q
  have hd : Dense (closedPoints ↥(pullback u y)) := by
    rw [dense_iff_closure_eq, closure_closedPoints]
  obtain ⟨z, hz⟩ := hd.nonempty
  let v := pointOfClosedPoint q z hz
  have hv : v ≫ q = 𝟙 _ := pointOfClosedPoint_comp q z hz
  refine ⟨v ≫ pullback.fst u y, ?_⟩
  rw [Category.assoc, pullback.condition, ← Category.assoc, hv, Category.id_comp]

/-- The actual geometric fibre of the base scheme can be read on a
same-field lift, retaining properness, nodality and native H¹. -/
theorem prestableGeometricFibre_descends {S T X : Scheme.{0}} {g : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] [LocallyOfFiniteType u]
    (H : ∀ (K : Type) [Field K] [IsAlgClosed K] (z : Spec (CommRingCat.of K) ⟶ T),
      Nonempty (PrestableFieldFibre (pullback.snd (pullback.snd p u) z) g))
    (K : Type) [Field K] [IsAlgClosed K] (y : Spec (CommRingCat.of K) ⟶ S) :
    Nonempty (PrestableFieldFibre (pullback.snd p y) g) := by
  obtain ⟨z, hz⟩ := exists_geometricPoint_lift u K y
  obtain ⟨b⟩ := H K z
  rw [← hz]
  let e := iteratedPullbackIso p u z
  refine ⟨prestableFieldFibre_of_iso b e.symm ?_⟩
  change e.inv ≫ pullback.snd (pullback.snd p u) z = pullback.snd p (z ≫ u)
  rw [← iteratedPullbackIso_snd p u z, ← Category.assoc, e.inv_hom_id, Category.id_comp]

/-- The lifted ordered section is the pullback of the original section. -/
theorem cartesianMarkedSection_isPullback {S T X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) (s : Fin n → (S ⟶ X)) (hs : ∀ i, s i ≫ p = 𝟙 S)
    (j : Fin n) :
    IsPullback (cartesianMarks p u s hs j) u (pullback.fst p u) (s j) := by
  let q := pullback.snd p u
  refine IsPullback.of_isLimit' ⟨cartesianMarks_fst p u s hs j⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ q) ?_ ?_ ?_
  · intro c
    have h : c.fst ≫ q ≫ u = c.snd := by
      have e := congrArg (fun m => m ≫ p) c.condition
      simpa only [Category.assoc, pullback.condition, hs j, Category.comp_id, q] using e
    apply pullback.hom_ext
    · rw [Category.assoc, cartesianMarks_fst, ← Category.assoc, Category.assoc c.fst q u,
      h, c.condition]
    · rw [Category.assoc, cartesianMarks_snd, Category.comp_id]
  · intro c
    have e := congrArg (fun m => m ≫ p) c.condition
    simpa only [Category.assoc, pullback.condition, hs j, Category.comp_id, q] using e
  · intro c w h _
    rw [← h, Category.assoc, cartesianMarks_snd, Category.comp_id]

/-- The original ordered sections are pairwise disjoint when their
literal Cartesian marked sections are disjoint after a surjective base map. -/
theorem cartesianMarks_disjoint_descends {S T X : Scheme.{0}} {n : ℕ}
    (p : X ⟶ S) (u : T ⟶ S) [Surjective u] (s : Fin n → (S ⟶ X))
    (hs : ∀ i, s i ≫ p = 𝟙 S)
    (h : Pairwise (fun i j => Disjoint (Set.range (cartesianMarks p u s hs i))
      (Set.range (cartesianMarks p u s hs j)))) :
    Pairwise (fun i j => Disjoint (Set.range (s i)) (Set.range (s j))) := by
  let a := pullback.fst p u
  have hRange (i : Fin n) : Set.range (cartesianMarks p u s hs i) = a ⁻¹' Set.range (s i) := by
    let e := (cartesianMarkedSection_isPullback p u s hs i).isoPullback
    rw [← (cartesianMarkedSection_isPullback p u s hs i).isoPullback_hom_fst]
    change Set.range (pullback.fst a (s i) ∘ e.hom) = _
    have hSurj : Function.Surjective e.hom := e.hom.homeomorph.surjective
    rw [Set.range_comp, hSurj.range_eq, Set.image_univ, Scheme.Pullback.range_fst]
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨w, hw⟩ := a.surjective x
  apply Set.disjoint_left.mp (h hij)
  · rw [hRange i]
    change a w ∈ Set.range (s i)
    simpa only [hw] using hi
  · rw [hRange j]
    change a w ∈ Set.range (s j)
    simpa only [hw] using hj

/-- The original scheme and marks meet the geometric stability
condition as soon as their actual pullback does. -/
theorem geometricAutomorphisms_finite_descends {S T : Scheme.{0}} {g n : ℕ}
    (F : PointedPrestableFamily S g n) (u : T ⟶ S)
    [Surjective u] [LocallyOfFiniteType u]
    (hF : HasFiniteGeometricAutomorphisms (cartesianPrestableFamily F u)) :
    HasFiniteGeometricAutomorphisms F := by
  intro K _ _ y
  obtain ⟨z, hz⟩ := exists_geometricPoint_lift u K y
  let e := iteratedCartesianMarkedIso F.projection u z F.marks F.section_eq
  let G := cartesianPrestableFamily F u
  have hG : Finite (MarkedFamilyIso (pullback.snd G.projection z)
      (pullback.snd G.projection z) (fibreMarks G z) (fibreMarks G z)) := hF K z
  let p := F.projection
  let m := cartesianMarks p u F.marks F.section_eq
  let mz := cartesianMarks (pullback.snd p u) z m (cartesianMarks_snd p u F.marks F.section_eq)
  have : Finite (MarkedFamilyIso (pullback.snd (pullback.snd p u) z)
      (pullback.snd (pullback.snd p u) z) mz mz) := hG
  rw [← hz]
  exact Finite.of_injective e.automorphismEquiv.symm e.automorphismEquiv.symm.injective

end WP.AlgebraicGeometry.MarkedCurves
