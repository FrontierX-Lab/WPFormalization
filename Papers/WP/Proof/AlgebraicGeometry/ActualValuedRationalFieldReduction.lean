import Papers.WP.Proof.AlgebraicGeometry.ActualValuedAddLeaf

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

variable [IsAlgClosed K] {q : X ⟶ Spec (CommRingCat.of K)}
    {s : Fin n → (Spec (CommRingCat.of K) ⟶ X)}
    {V : Type} [CommRing V] [Algebra V K]

omit [IsAlgClosed K] in
theorem decorated (h : RationalComponentStable q s)
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (hs : ∀ i, SmoothAt q (s i (groundPoint K))) :
    Decorated Set.univ (values (𝟙 X) s) := by
  constructor
  · intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) ⟨groundPoint K,rfl⟩ ⟨groundPoint K,he.symm⟩
  · intro i
    let z := s i (groundPoint K)
    have : IsDomain (X.presheaf.stalk z) := actualSmoothAt_stalk_isDomain q z (hs i)
    let D : IrreducibleComponent X := ⟨_,irreducibleComponent_mem_irreducibleComponents z⟩
    have hD : z ∈ D.val := mem_irreducibleComponent
    exact ⟨D,⟨Set.mem_univ _,hD⟩,fun W hw => Subtype.ext
      (actual_uniqueComponent_of_integralStalk z W.val D.val W.property D.property hw.2 hD)⟩
  intro D _
  obtain ⟨i,hi,_,hr,ht⟩ := h D.val D.property
  apply ht.trans
  apply Set.encard_le_encard_of_injOn _ i.isClosedEmbedding.injective.injOn
  intro y hy
  have hyD : i y ∈ D.val := hr.le (Set.mem_range_self y)
  refine ⟨hyD,?_⟩
  rcases hy with ⟨j,w,hw⟩ | ⟨W,hW,he,hw⟩
  · exact Or.inl ⟨j,(congrArg (s j) (Subsingleton.elim (groundPoint K) w)).trans hw⟩
  exact Or.inr ⟨hyD,⟨W,hW⟩,Set.mem_univ _,fun e => he (congrArg Subtype.val e),hw⟩

variable [IsReduced X] [ConnectedSpace ↥X]

theorem subtrees (h : PrestableFieldFibre q 0) (ht : RationalComponentStable q s)
    (hl : LineCase (Extends V K)) (hg : Glue (Extends V K))
    (r : ℕ) (A : Set (IrreducibleComponent X)) (hr : A.ncard ≤ r)
    (ha : A.Nonempty) (hc : Joined A) : OnSubtree (Extends V K) q A := by
  obtain ⟨hC,hN,_⟩ := actual_prestable_fibre_finite_componentOverlaps h
  let : Finite (IrreducibleComponent X) := hC
  let : Finite ↥(irreducibleComponentOverlap X) := hN.to_subtype
  let : IsProper q := h.proper
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let : IsNoetherian X := ⟨⟩
  induction r using Nat.strong_induction_on generalizing A with
  | h r ih =>
    intro t U _ p _ hp a has had
    by_cases hn : A.Nontrivial
    · obtain ⟨D,E,x,y,hd,he,hne⟩ := two_tips (isTree h ht) hc hn
      have hlt : (remove A D).ncard < r := by
        apply lt_of_lt_of_le _ hr
        exact Set.ncard_lt_ncard ⟨fun _ hw => hw.1,fun hu => (hu hd.1).2 rfl⟩
      exact add_leaf h hl hg hd he hne
        (ih _ hlt _ le_rfl ⟨E,he.1,hne⟩ (hc.remove_tip hd (no_triple h.nodal))) p hp a has had
    obtain ⟨D,hD⟩ := ha
    have hsing := (Set.not_nontrivial_iff.mp hn).eq_singleton_of_mem hD
    subst A
    exact single h hl D p hp a has had

/-- Reduction of the valuative extension problem for a stable rational
field curve to projective lines and gluing along a last marked point. -/
theorem field_extension (h : PrestableFieldFibre q 0)
    (hs : ∀ i, s i ≫ q = 𝟙 _)
    (hd : Pairwise fun i j => Disjoint (Set.range (s i)) (Set.range (s j)))
    (hm : ∀ i, SmoothAt q (s i (groundPoint K)))
    [Finite (MarkedFamilyIso q q s s)]
    (hl : LineCase (Extends V K)) (hg : Glue (Extends V K)) : Extends V K n X q s := by
  have ht := actualField_rationalComponentStable_of_closedLineComponents q h s hs
    (actualGenusZero_closedComponent_exists_line q h)
  let : Finite (IrreducibleComponent X) := (actual_prestable_fibre_finite_componentOverlaps h).1
  have hc : Joined (Set.univ : Set (IrreducibleComponent X)) := by
    rintro P ⟨D,_,hD⟩ ⟨E,_,hE⟩
    obtain ⟨U,W,hu,hw,hy⟩ := crossing P ⟨D,hD⟩ ⟨E,hE⟩
    exact ⟨U,Set.mem_univ _,W,Set.mem_univ _,hu,hw,hy⟩
  have he : (Set.univ : Set (IrreducibleComponent X)).Nonempty := by
    let x := Classical.choice (inferInstance : Nonempty ↥X)
    exact ⟨⟨_,irreducibleComponent_mem_irreducibleComponents x⟩,Set.mem_univ _⟩
  have hp : Set.range (𝟙 X) = locus Set.univ := by
    ext x
    exact ⟨fun _ => ⟨⟨_,irreducibleComponent_mem_irreducibleComponents x⟩,Set.mem_univ _,
      mem_irreducibleComponent⟩,fun _ => ⟨x,rfl⟩⟩
  have hh := subtrees h ht hl hg _ _ le_rfl he hc (𝟙 X) hp s
    (fun i => by rw [Category.id_comp,hs]) (decorated ht hd hm)
  rwa [Category.id_comp] at hh

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Cutting
