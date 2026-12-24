import Papers.WP.Proof.AlgebraicGeometry.ActualValuedCutPushout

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

def locus (A : Set (IrreducibleComponent X)) : Set X := {x | ∃ D ∈ A, x ∈ D.val}

theorem locus_closed [IsNoetherian X] (A : Set (IrreducibleComponent X)) : IsClosed (locus A) := by
  let : Finite (IrreducibleComponent X) := NoetherianSpace.finite_irreducibleComponents.to_subtype
  have he : locus A = ⋃ D : A, D.val.val := by
    ext x
    simp [locus]
  rw [he]
  exact isClosed_iUnion_of_finite (fun D => isClosed_of_mem_irreducibleComponents _ D.val.property)

structure Cut (q : X ⟶ k) (p : Y ⟶ X) (A : Set (IrreducibleComponent X))
    (D : IrreducibleComponent X) (x : X) where
  rest : Scheme.{0}
  i : projectiveLine K ⟶ Y
  j : rest ⟶ Y
  u : k ⟶ projectiveLine K
  v : k ⟶ rest
  left : IsClosedImmersion i
  right : IsClosedImmersion j
  reduced : IsReduced rest
  left_range : Set.range (i ≫ p) = D.val
  right_range : Set.range (j ≫ p) = locus (remove A D)
  ground : i ≫ p ≫ q = lineStructureMorphism K
  pushout : IsPushout u v i j
  section_eq : (u ≫ i) ≫ p ≫ q = 𝟙 _
  image : (u ≫ i ≫ p) (groundPoint K) = x

attribute [instance] Cut.left Cut.right Cut.reduced

variable {A : Set (IrreducibleComponent X)} {D : IrreducibleComponent X} {x : X}
    {q : X ⟶ Spec (CommRingCat.of K)} {p : Y ⟶ X} [IsClosedImmersion p]

set_option maxHeartbeats 1050000 in
-- Use the original closed intersection to exclude a hidden thickening of the node.
/-- The closed subtree is the scheme pushout of the leaf P¹ and the remaining
closed subtree, with the original attaching point as both new markings. -/
theorem cut_exists [IsAlgClosed K] [IsNoetherian X] [IsReduced X] [IsReduced Y]
    (h : PrestableFieldFibre q 0) (hp : Set.range p = locus A)
    (hd : Tip A D x) : Nonempty (Cut q p A D x) := by
  let : IsReduced (projectiveLine K) := WP.Geometry.ProjectiveLineGeometry.projectiveLine_reduced K
  obtain ⟨a,ha,hg,hr⟩ := actualGenusZero_closedComponent_exists_line q h D.val D.property
  have hap : Set.range a ⊆ Set.range p := by
    rw [hr,hp]
    exact fun _ hy => ⟨D,hd.1,hy⟩
  obtain ⟨i,hi⟩ := reducedClosedImmersion_exists_lift_of_range_subset a p hap
  let B : Closeds X := ⟨locus (remove A D),locus_closed _⟩
  let J := vanishingIdeal B
  let : IsReduced J.subscheme := vanishingIdeal_subscheme_isReduced B
  have hr' : Set.range J.subschemeι = locus (remove A D) := J.range_subschemeι
  have hjp : Set.range J.subschemeι ⊆ Set.range p := by
    rw [hr',hp]
    rintro _ ⟨W,hW,hy⟩
    exact ⟨W,hW.1,hy⟩
  obtain ⟨j,hj⟩ := reducedClosedImmersion_exists_lift_of_range_subset J.subschemeι p hjp
  have : IsClosedImmersion i := by
    have : IsClosedImmersion (i ≫ p) := by rw [hi]; infer_instance
    exact IsClosedImmersion.of_comp i p
  have : IsClosedImmersion j := by
    have : IsClosedImmersion (j ≫ p) := by rw [hj]; infer_instance
    exact IsClosedImmersion.of_comp j p
  rw [← hi] at hr hg
  rw [← hj] at hr'
  have hsub : Set.range (j ≫ p) ⊆ otherComponentSet D.val := by
    rw [hr']
    rintro _ ⟨W,hW,hw⟩
    exact ⟨W.val,W.property,fun e => hW.2 (Subtype.ext e),hw⟩
  have hcov : Set.range i ∪ Set.range j = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨W,hW,hw⟩ := hp.le (Set.mem_range_self z)
    by_cases he : W = D
    · subst W
      obtain ⟨w,hw'⟩ := hr.symm.le hw
      exact Or.inl ⟨w,p.injective hw'⟩
    obtain ⟨w,hw'⟩ := hr'.symm.le (show p z ∈ locus (remove A D) from ⟨W,⟨hW,he⟩,hw⟩)
    exact Or.inr ⟨w,p.injective hw'⟩
  have hx : D.val ∩ Set.range (j ≫ p) = {x} := by
    rw [hr']
    apply Set.Subset.antisymm
    · rintro z ⟨hz,W,hW,hw⟩
      exact hd.unique_point hW hz hw
    obtain ⟨W,hW,hn,hw⟩ := hd.2.1.2
    exact Set.singleton_subset_iff.mpr ⟨hd.2.1.1,W,⟨hW,hn⟩,hw⟩
  obtain ⟨u,v,he,hu,hu'⟩ := point_pushout h hr hsub hcov x hx
  exact ⟨⟨_,i,j,u,v,inferInstance,inferInstance,inferInstance,hr,hr',
    (Category.assoc _ _ _).symm.trans hg,he,hu,hu'⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
