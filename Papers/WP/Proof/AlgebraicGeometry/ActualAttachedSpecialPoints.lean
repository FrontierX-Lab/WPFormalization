import Papers.WP.Proof.AlgebraicGeometry.ActualRationalFourComponentCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualFieldConstantsConnected
import Papers.WP.Proof.AlgebraicGeometry.ActualStableGenusZeroGeometricRigidity

/-! Stability of two rational curves attached along their last labelled points. -/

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

variable {p : X ⟶ Spec (CommRingCat.of K)} {q : Y ⟶ Spec (CommRingCat.of K)}
    {r : Z ⟶ Spec (CommRingCat.of K)}
    {a : Fin (m + 1) → (Spec (CommRingCat.of K) ⟶ X)}
    {b : Fin (l + 1) → (Spec (CommRingCat.of K) ⟶ Y)}
    {c : Fin n → (Spec (CommRingCat.of K) ⟶ Z)}
    {i : X ⟶ Z} {j : Y ⟶ Z} {D : Set Z}

private theorem larger {B : Set Y} (h : B ∈ irreducibleComponents Y)
    (hy : RationalComponentStable q b) (t : k ⟶ Y) : ¬ B ⊆ Set.range t := by
  obtain ⟨v,hv,_,hr,_⟩ := hy B h
  intro hs
  have hu (x y : projectiveLine K) : x = y := by
    obtain ⟨u,hu⟩ := hs (hr.le (Set.mem_range_self x))
    obtain ⟨w,hw⟩ := hs (hr.le (Set.mem_range_self y))
    exact v.injective (hu.symm.trans ((congrArg t (Subsingleton.elim _ _)).trans hw))
  have he := hu (WP.Geometry.ProjectiveLineSpecialPoints.affinePoint K 0 (groundPoint K))
    (WP.Geometry.ProjectiveLineSpecialPoints.affinePoint K 1 (groundPoint K))
  exact Set.disjoint_left.mp (WP.Geometry.ProjectiveLineSpecialPoints.zero_one_disjoint K)
    ⟨groundPoint K,he⟩ (Set.mem_range_self (groundPoint K))

private theorem other_from_image {A : Set X} (hA : A ∈ irreducibleComponents X)
    (h : ¬ A ⊆ i ⁻¹' D) {x : X} (hx : x ∈ A) : i x ∈ otherComponentSet D := by
  obtain ⟨B,hB,hb⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
    (i '' A) (hA.1.image i i.continuous.continuousOn)
  exact ⟨B,hB,fun e => h (Set.image_subset_iff.mp (hb.trans e.le)),hb ⟨x,hx,rfl⟩⟩

/-- In either half, the last mark becomes a genuine intersection with a
different component. The remaining labels keep their special-point status. -/
theorem special_image [IsClosedImmersion i] [IsClosedImmersion j]
    (hd : D ∈ irreducibleComponents Z) (hle : D ⊆ Set.range i)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hy : RationalComponentStable q b)
    (hc : ∀ t : Fin m, ∃ u, c u = a t.castSucc ≫ i) (x : X)
    (hx : x ∈ markedSet a ∪ otherComponentSet (i ⁻¹' D)) :
    i x ∈ markedSet c ∪ otherComponentSet D := by
  rcases hx with ⟨t,z,rfl⟩ | ⟨A,hA,hne,hx⟩
  · cases t using Fin.lastCases with
    | last =>
      right
      rw [← Scheme.Hom.comp_apply,hs.w,Scheme.Hom.comp_apply]
      let y := b (Fin.last l) z
      have hB := irreducibleComponent_mem_irreducibleComponents y
      apply other_from_image hB _ (show y ∈ irreducibleComponent y from mem_irreducibleComponent)
      intro h
      apply larger hB hy (b (Fin.last l))
      intro w hw
      obtain ⟨v,hv⟩ := hle (h hw)
      obtain ⟨u,_,hu⟩ := Scheme.exists_preimage_of_isPullback hs v w hv
      exact ⟨u,hu⟩
    | cast t =>
      obtain ⟨u,hu⟩ := hc t
      left
      exact ⟨u,z,congrArg (fun f => f z) hu⟩
  right
  apply other_from_image hA _ hx
  have hpre := component_preimage_of_embedding i i.isClosedEmbedding.isEmbedding _ hd hle
  exact fun h => hne (Set.Subset.antisymm h (hA.2 hpre.1 h))

/-- The component of a glued curve represented on one closed side
has the same projective parametrization and at least its original special points. -/
theorem stable_side [IsClosedImmersion i] [IsClosedImmersion j] (hi : i ≫ r = p)
    (hs : IsPullback (a (Fin.last m)) (b (Fin.last l)) i j)
    (hx : RationalComponentStable p a) (hy : RationalComponentStable q b)
    (hc : ∀ t : Fin m, ∃ u, c u = a t.castSucc ≫ i)
    (hd : D ∈ irreducibleComponents Z) (hle : D ⊆ Set.range i) :
    ∃ v : projectiveLine K ⟶ Z, IsClosedImmersion v ∧ v ≫ r = lineStructureMorphism K ∧
      Set.range v = D ∧ 3 ≤ (componentSpecialSet c D v).encard := by
  have hpre := component_preimage_of_embedding i i.isClosedEmbedding.isEmbedding _ hd hle
  obtain ⟨u,hu,hg,hr,ht⟩ := hx _ hpre
  refine ⟨u ≫ i,inferInstance,by rw [Category.assoc,hi,hg],?_,ht.trans ?_⟩
  · change Set.range (i ∘ u) = D
    rw [Set.range_comp, hr, Set.image_preimage_eq_of_subset hle]
  exact Set.encard_mono (fun z hz => special_image hd hle hs hy hc (u z) hz)

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
