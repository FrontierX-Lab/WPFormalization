import Papers.WP.Proof.AlgebraicGeometry.ActualValuedEtaleConicPrestable
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedBubbleStabilizer

/-! Transport of a rational tail through a neighbourhood of its centre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))
open NonzeroProjectiveLine ProjectiveNodeComponents ProjectiveLineSpecialPoints
open ProjectiveComponentSpecialPoints NodeIntersection ComponentStability
open WP.AlgebraicGeometry.NodalH1
open scoped WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine

open scoped WP.Geometry.GeneralFieldFibre

variable {K : Type} [Field K] {X' Y' Z' : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "π" => lineStructureMorphism K
local notation "o₀" => projectiveOrigin K

open Cutting Generic AxisChart WP.Geometry.Prestable
namespace Bubble


variable {g n m : ℕ} {p : S ⟶ Spec (CommRingCat.of K)}
    {s : Spec (CommRingCat.of K) ⟶ S} {f : T ⟶ S} (C : Bubble s f)


local notation "I" => ProjectiveLineInfinity.embedding K

theorem on_main {r : T ⟶ k} [IsProper r] {a : k ⟶ S} {b : k ⟶ T}
    (hb : b ≫ r = 𝟙 _) (h : b ≫ f = a) (ha : Disjoint (Set.range a) (Set.range s)) :
    b = a ≫ C.main := by
  have : IsClosedImmersion (b ≫ r) := by rw [hb]; infer_instance
  have := IsClosedImmersion.of_comp b r
  have hsub : Set.range b ⊆ Set.range C.main := by
    rintro _ ⟨z,rfl⟩
    rcases C.cover.symm.le (Set.mem_univ (b z)) with hw | ⟨x,hx⟩
    · exact hw
    have ht := congrArg f hx
    rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,C.tail_eq,h] at ht
    exact (Set.disjoint_left.mp ha ⟨z,rfl⟩ ⟨π x,ht⟩).elim
  obtain ⟨l,hl⟩ := reducedClosedImmersion_exists_lift_of_range_subset b C.main hsub
  have hl' : l = a := by
    rw [← h,← hl,Category.assoc,C.section_eq,Category.comp_id]
  rw [← hl,hl']

/-- Gluing at a pivot and adding two distinct markings on the exceptional
component preserves finiteness of the automorphism group. -/
theorem stable [IsAlgClosed K] {r : T ⟶ k} [IsProper r] [IsReduced T]
    {a : Fin n → (k ⟶ S)} {c : Fin m → (k ⟶ T)} (i : Fin n) (E : Bubble (a i) f)
    (z : k ⟶ Spec (CommRingCat.of ℂ))
    (hp : PrestableFieldFibre p g) (he : f ≫ p = r)
    (ha : ∀ t, a t ≫ p = 𝟙 _) (hc : ∀ t, c t ≫ r = 𝟙 _)
    (hd : Pairwise fun u v => Disjoint (Set.range (a u)) (Set.range (a v)))
    (ho : ∀ t, ∃ u, c u ≫ f = a t)
    (ht : ∀ t : Fin 2, ∃ u, c u = three t.castSucc ≫ E.tail)
    [Finite (MarkedFamilyIso p p a a)] : Finite (MarkedFamilyIso r r c c) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    let τ := Equiv.swap i (Fin.last n)
    let d := a ∘ τ
    have hd' : d (Fin.last n) = a i := by simp [d,τ]
    have : Finite (MarkedFamilyIso p p d d) := by
      apply finite_refine (a := a) (Iso.refl _) (Category.id_comp _)
      intro t
      exact ⟨τ.symm t,by simp [d]⟩
    have := finite_three z
    have := atWorstNodal_isReduced p hp.nodal
    have := ProjectiveLineGeometry.projectiveLine_reduced K
    have hmeet : IsPullback (d (Fin.last n)) (three (Fin.last 2)) E.main E.tail := by
      rw [hd']; exact E.meet
    refine finite_with_labels hp (line_field z) (by rw [← he,E.main_ground])
      (by rw [← he,E.tail_ground (ha i)]) hmeet E.cover (fun j => ha (τ j)) three_ground ?_ ht
    intro t
    obtain ⟨u,hu⟩ := ho (τ t.castSucc)
    have hne : τ t.castSucc ≠ i := by
      rw [show i = τ (Fin.last n) from (Equiv.swap_apply_right _ _).symm]
      exact τ.injective.ne (Fin.castSucc_ne_last _)
    exact ⟨u, E.on_main (hc u) hu (hd hne)⟩

end Bubble

end WP.AlgebraicGeometry.MarkedCurves.SepTree
