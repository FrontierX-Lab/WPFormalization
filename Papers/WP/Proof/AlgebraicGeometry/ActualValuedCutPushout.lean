import Papers.WP.Proof.AlgebraicGeometry.ActualValuedIntersectionPoint

/-! Separating a stable rational tree along its attaching points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting

variable {K : Type} [Field K] {X Y Z T U : Scheme.{0}} {m n l : ℕ}
local notation "k" => Spec (CommRingCat.of K)


open WP.Geometry.ComponentStability WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.NonzeroProjectiveLine RationalTree TopologicalSpace
open Scheme.IdealSheafData

variable [IsAlgClosed K] [IsNoetherian X] {q : X ⟶ Spec (CommRingCat.of K)}
    [IsReduced T] [IsReduced U]
    {p : Y ⟶ X} [IsClosedImmersion p]
    {i : U ⟶ Y} [IsClosedImmersion i] {j : T ⟶ Y} [IsClosedImmersion j]
    {D : IrreducibleComponent X}

/-- The intersection inside a subtree embeds into the intersection of
the original component with the full original complement. -/
theorem point_iso (h : PrestableFieldFibre q 0)
    (hi : Set.range (i ≫ p) = D.val)
    (hj : Set.range (j ≫ p) ⊆ otherComponentSet D.val)
    [Nonempty ↥(pullback i j)] [Subsingleton ↥(pullback i j)] :
    IsIso (pullback.fst i j ≫ i ≫ p ≫ q) := by
  let : IsProper q := h.proper
  let a := i ≫ p
  let b := otherComponentsι D.val
  let L := pullback a b
  let f := pullback.fst a b
  let : Finite ↥L := finite_closedComponent_intersection q h D.val D.property a hi
  let : IsReduced L :=
    actualNodal_closedComponentIntersection_isReduced q h.nodal D.val D.property a hi
  obtain ⟨v,hv⟩ := reducedClosedImmersion_exists_lift_of_range_subset (j ≫ p) b
    (hj.trans (range_otherComponentsι D.val).symm.le)
  have he : pullback.fst i j ≫ a = (pullback.snd i j ≫ v) ≫ b := by
    rw [Category.assoc, hv, ← Category.assoc, pullback.condition, Category.assoc]
  let w := pullback.lift _ _ he
  have hw : w ≫ f = pullback.fst i j := pullback.lift_fst _ _ _
  let : IsClosedImmersion (w ≫ f) := by rw [hw]; infer_instance
  let : IsClosedImmersion w := IsClosedImmersion.of_comp w f
  have hIso := subsingleton_iso (f ≫ a ≫ q) w
  rw [← Category.assoc, hw] at hIso
  rw [← Category.assoc i]
  exact hIso

/-- An intersection consisting topologically of a single point gives a
scheme pushout along that very rational point. -/
theorem point_pushout [IsReduced Y] (h : PrestableFieldFibre q 0)
    (hi : Set.range (i ≫ p) = D.val)
    (hj : Set.range (j ≫ p) ⊆ otherComponentSet D.val)
    (hc : Set.range i ∪ Set.range j = Set.univ)
    (x : X) (hx : D.val ∩ Set.range (j ≫ p) = {x}) :
    ∃ (u : k ⟶ U) (v : k ⟶ T), IsPushout u v i j ∧
      (u ≫ i) ≫ p ≫ q = 𝟙 _ ∧ (u ≫ i ≫ p) (groundPoint K) = x := by
  let f := pullback.fst i j ≫ i ≫ p
  have hf (w : ↥(pullback i j)) : f w = x := by
    have hm : f w ∈ D.val ∩ Set.range (j ≫ p) := by
      refine ⟨hi.le (Set.mem_range_self _),pullback.snd i j w,?_⟩
      exact congrArg (fun l => l w) (pullback.condition_assoc (f := i) (g := j) p).symm
    rwa [hx, Set.mem_singleton_iff] at hm
  have : Subsingleton ↥(pullback i j) :=
    ⟨fun y z => f.injective ((hf y).trans (hf z).symm)⟩
  have : Nonempty ↥(pullback i j) := by
    obtain ⟨ha,hb⟩ := hx.symm.le (Set.mem_singleton x)
    obtain ⟨y,hy⟩ := hi.symm.le ha
    obtain ⟨z,hz⟩ := hb
    obtain ⟨w,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := i) (g := j) y z
      (p.injective (hy.trans hz.symm))
    exact ⟨w⟩
  let r := pullback.fst i j ≫ i ≫ p ≫ q
  have : IsIso r := point_iso h hi hj
  let e := asIso r
  refine ⟨e.inv ≫ pullback.fst i j, e.inv ≫ pullback.snd i j, ?_, ?_, ?_⟩
  · exact (reducedClosedUnion_isPushout i j hc).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  · rw [Category.assoc,Category.assoc]
    exact e.inv_hom_id
  rw [Category.assoc]
  exact hf _

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
