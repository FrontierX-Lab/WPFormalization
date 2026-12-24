import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierSum
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineTargetSectionMap
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineOverlapCompositeGround

/-! Simultaneous affine refinements of the Cartier marking and canonical chart
near a closed-fibre point over an arbitrary local base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing
open scoped nonZeroDivisors

attribute [local instance] WP.Geometry.Prestable.SmoothSectionNeighbourhood.open_j

namespace WP.AlgebraicGeometry.MarkedCurves

variable {V : Type} [CommRing V] [IsLocalRing V] {g n : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of V)) g n)

private abbrev X := F.prestable.curve
private abbrev p := F.prestable.projection
private abbrev s (i : Fin n) := F.prestable.marks i

omit [IsLocalRing V] in
private theorem mark_kernel {U : (X F).affineOpens} (k : Fin n)
    (hs : s F k ⁻¹ᵁ U.val = ⊤) :
    (s F k).ker.ideal U = RingHom.ker (affineTargetSectionMap (s F k) hs).hom := by
  let : IsClosedImmersion (s F k) := stableMarked_section_isClosedImmersion F k
  rw [Scheme.Hom.ker_apply, affineTargetSectionMap_eq_app_transport, CommRingCat.hom_comp]
  apply (RingHom.ker_comp_of_injective _ _).symm
  have hi : IsIso (((Spec (CommRingCat.of V)).presheaf.map (eqToHom hs.symm).op) ≫
      (Scheme.ΓSpecIso (CommRingCat.of V)).hom) := inferInstance
  exact (ConcreteCategory.bijective_of_isIso _).1

omit [IsLocalRing V] in
private theorem mark_residue {U : (X F).affineOpens} (k : Fin n)
    (hs : s F k ⁻¹ᵁ U.val = ⊤) :
    let _ := actualAffineMapAlgebra (U.property.fromSpec ≫ p F)
    ∀ a : Γ(X F,U.val), ∃ r : V, a - algebraMap V Γ(X F,U.val) r ∈ (s F k).ker.ideal U := by
  intro _
  let φ := affineTargetSectionMap (s F k) hs
  let v := Spec.preimage (U.property.fromSpec ≫ p F)
  have he : v ≫ φ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, ← Category.assoc, Spec.map_id]
    rw [show Spec.map φ ≫ U.property.fromSpec = s F k from
      specMap_affineTargetSectionMap (s F k) hs U.property]
    exact F.prestable.section_eq k
  intro a
  refine ⟨φ a, ?_⟩
  rw [mark_kernel F k hs, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact (congrArg (fun q : CommRingCat.of V ⟶ CommRingCat.of V => q (φ a)) he).symm

omit [IsLocalRing V] in
private theorem ideal_top (i : Fin n) (U : (X F).affineOpens)
    (h : Disjoint (Set.range (s F i)) (U.val : Set (X F))) :
    (s F i).ker.ideal U = ⊤ := by
  let σ := s F i
  let : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F i
  have hS : (σ.ker.support : Set (X F)) = Set.range σ := by
    rw [Scheme.Hom.support_ker, σ.isClosedEmbedding.isClosed_range.closure_eq]
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  have hDisj := σ.ker.coe_support_inter U
  have hImage := U.property.fromSpec_image_zeroLocus (σ.ker.ideal U)
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hx' : U.property.fromSpec x ∈
      (X F).zeroLocus (U := U.val) (σ.ker.ideal U) ∩ (U.val : Set (X F)) := by
    rw [← hImage]
    exact ⟨x,hx,rfl⟩
  rw [← hDisj,hS] at hx'
  exact Set.disjoint_left.mp h hx'.1 hx'.2

private theorem mark_neighbourhood (y : X F) (hy : p F y = closedPoint V) :
    ∃ O : (X F).Opens, y ∈ O ∧ ∀ i, (s F i (closedPoint V) = y ∧
      O ≤ (F.prestable.smoothMarks i).j.opensRange) ∨
        Disjoint (Set.range (s F i)) (O : Set (X F)) := by
  have hi (i : Fin n) : ∃ O : (X F).Opens, y ∈ O ∧
      ((s F i (closedPoint V) = y ∧ O ≤ (F.prestable.smoothMarks i).j.opensRange) ∨
        Disjoint (Set.range (s F i)) (O : Set (X F))) := by
    by_cases h : y ∈ Set.range (s F i)
    · obtain ⟨x,rfl⟩ := h
      have he : x = closedPoint V := by
        rw [← Scheme.Hom.comp_apply, show s F i ≫ p F = _ from F.prestable.section_eq i] at hy
        exact hy
      subst x
      let N := F.prestable.smoothMarks i
      exact ⟨N.j.opensRange,⟨N.sectionLift (closedPoint V),
        congrArg (fun m => m (closedPoint V)) N.factor⟩,Or.inl ⟨rfl,le_rfl⟩⟩
    · let _ : IsClosedImmersion (s F i) := stableMarked_section_isClosedImmersion F i
      exact ⟨⟨_,(s F i).isClosedEmbedding.isClosed_range.isOpen_compl⟩,h,
        Or.inr disjoint_compl_right⟩
  choose O ho hx using hi
  refine ⟨⟨⋂ i, (O i : Set (X F)),isOpen_iInter_of_finite (fun i => (O i).isOpen)⟩,
    Set.mem_iInter.mpr ho,fun i => ?_⟩
  have hle : (⋂ i, (O i : Set (X F))) ⊆ (O i : Set (X F)) := Set.iInter_subset _ i
  exact (hx i).imp (fun h => ⟨h.1,fun _ hz => h.2 (hle hz)⟩) (fun h => h.mono_right hle)

omit [IsLocalRing V] in
private theorem regular_on_subopen {U W : (X F).affineOpens} (hle : U ≤ W)
    {t : Γ(X F,W.val)} (ht : t ∈ nonZeroDivisorsRight Γ(X F,W.val)) :
    ((X F).presheaf.map (homOfLE (show U.val ≤ W.val from hle)).op).hom t ∈
      nonZeroDivisorsRight Γ(X F,U.val) := by
  let R := Γ(X F,W.val)
  let A := Γ(X F,U.val)
  let f := ((X F).presheaf.map (homOfLE (show U.val ≤ W.val from hle)).op).hom
  have hflat : f.Flat := by
    have h' : U.val ≤ (𝟙 (X F)) ⁻¹ᵁ W.val := hle
    simpa [f,Scheme.Hom.appLE] using
      Scheme.Hom.flat_appLE (𝟙 (X F)) W.property U.property h'
  let : Algebra R A := f.toAlgebra
  let : Module.Flat R A := (RingHom.flat_algebraMap_iff (R := R) (S := A)).mp hflat
  have hreg : t ∈ R⁰ := by
    have hright := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr ht
    exact isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hright.left_of_commute (fun _ => Commute.all _ _), hright⟩
  intro x hx
  apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := A) hreg
  change f t * x = f t * 0
  rw [mul_comm _ x,hx,mul_zero]

set_option maxHeartbeats 1500000 in
-- Around a marked centre the other closed sections can be excluded simultaneously.
/-- On an arbitrarily small affine chart the genuine Cartier divisor is either
absent or is the graph of a section in a smooth open. -/
theorem actualStableClosedMark_logarithmicChart (y : X F) (hy : p F y = closedPoint V)
    {W : (X F).Opens} (hw : y ∈ W) :
    ∃ (U : (X F).affineOpens) (t : Γ(X F,U.val)), y ∈ U.val ∧ U.val ≤ W ∧
      (actualStableMarkingDivisorIdeal F).ideal U = Ideal.span {t} ∧
      t ∈ nonZeroDivisorsRight Γ(X F,U.val) ∧
      (IsUnit t ∨ Smooth (U.property.fromSpec ≫ p F) ∧
        let _ := actualAffineMapAlgebra (U.property.fromSpec ≫ p F)
        ∀ a : Γ(X F,U.val), ∃ r : V, a - algebraMap V Γ(X F,U.val) r ∈ Ideal.span {t}) := by
  classical
  obtain ⟨O,hyO,ho⟩ := mark_neighbourhood F y hy
  obtain ⟨Z,t,hyZ,he,ht⟩ := actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F y
  obtain ⟨U,hU,hyU,hu⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ W ⊓ O ⊓ Z.val from ⟨⟨hw,hyO⟩,hyZ⟩)
  let T : (X F).affineOpens := ⟨U,hU⟩
  have hTZ : T ≤ Z := hu.trans inf_le_right
  have hTO : T.val ≤ O := (hu.trans inf_le_left).trans inf_le_right
  let r := ((X F).presheaf.map (homOfLE (show T.val ≤ Z.val from hTZ)).op).hom t
  have hr : (actualStableMarkingDivisorIdeal F).ideal T = Ideal.span {r} := by
    rw [← (actualStableMarkingDivisorIdeal F).map_ideal hTZ,he,Ideal.map_span,
      Set.image_singleton]
    rfl
  refine ⟨T,r,hyU,(hu.trans inf_le_left).trans inf_le_left,hr,
    regular_on_subopen F hTZ ht,?_⟩
  rw [actualStableMarkingDivisorIdeal_affine] at hr
  have htop (i : Fin n) (hi : s F i (closedPoint V) ≠ y) : (s F i).ker.ideal T = ⊤ :=
    ideal_top F i T (((ho i).resolve_left (fun h => hi h.1)).mono_right hTO)
  by_cases hm : ∃ i, s F i (closedPoint V) = y
  · obtain ⟨i,hi⟩ := hm
    have hsj : O ≤ (F.prestable.smoothMarks i).j.opensRange :=
      ((ho i).resolve_right (fun d => Set.disjoint_left.mp d ⟨_,hi⟩ hyO)).2
    have hs : s F i ⁻¹ᵁ T.val = ⊤ :=
      (closedPoint_mem_iff _).mp (show s F i (closedPoint V) ∈ T.val from hi.symm ▸ hyU)
    have hm' (j : Fin n) (hj : j ≠ i) : (s F j).ker.ideal T = ⊤ := by
      apply htop
      intro he'
      exact Set.disjoint_left.mp (F.prestable.disjoint hj) ⟨_,he'⟩ ⟨_,hi⟩
    rw [Finset.prod_eq_single i (fun j _ hj =>
      (hm' j hj).trans Ideal.one_eq_top.symm) (by simp)] at hr
    refine Or.inr ⟨?_,?_⟩
    · let N := F.prestable.smoothMarks i
      let _ : Smooth (N.j ≫ p F) := N.smooth
      have hle : Set.range T.property.fromSpec ⊆ Set.range N.j := by
        rw [T.property.range_fromSpec]
        exact hTO.trans hsj
      let v := IsOpenImmersion.lift N.j T.property.fromSpec hle
      have hv : v ≫ N.j = T.property.fromSpec := IsOpenImmersion.lift_fac _ _ _
      let _ : IsOpenImmersion (v ≫ N.j) := by rw [hv]; infer_instance
      let _ : IsOpenImmersion v := IsOpenImmersion.of_comp v N.j
      rw [← hv,Category.assoc]
      infer_instance
    · rw [← hr]
      exact mark_residue F i hs
  · left
    push Not at hm
    apply Ideal.span_singleton_eq_top.mp
    rw [← hr]
    rw [← Ideal.one_eq_top]
    exact Finset.prod_eq_one (fun i _ => (htop i (hm i)).trans Ideal.one_eq_top.symm)

end WP.AlgebraicGeometry.MarkedCurves
