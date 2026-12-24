import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedDivisorBaseChange
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicLine

/-! The actual negative marking divisor reads as the original cotangent
along each of the ordered sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n) (k : Fin n)

private abbrev X := F.prestable.curve
private abbrev s := F.prestable.marks k
private abbrev D := actualStableMarkingDivisorIdeal F

private def otherMarkSupport : Set (X F) := ⋃ i : {i : Fin n // i ≠ k}, Set.range (F.prestable.marks i)

/-- The genuine complement of the other ordered sections. -/
def openAwayFromOtherMarks : (X F).Opens :=
  ⟨(otherMarkSupport F k)ᶜ, by
    have hc : IsClosed (otherMarkSupport F k) := by
      change IsClosed (⋃ i : {i : Fin n // i ≠ k}, Set.range (F.prestable.marks i.val))
      exact isClosed_iUnion_of_finite fun i =>
        (stableMarked_section_isClosedImmersion F i.val).isClosedEmbedding.isClosed_range
    exact hc.isOpen_compl⟩

private abbrev U := openAwayFromOtherMarks F k
private abbrev u := (U F k).ι

private theorem markRange_awayFromOthers : Set.range (s F k) ⊆ Set.range (u F k) := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x, rfl⟩
  change (s F k) x ∉ otherMarkSupport F k
  intro hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hd := F.prestable.disjoint (Ne.symm i.property)
  exact Set.disjoint_left.mp hd ⟨x, rfl⟩ hi

private def onOtherComplement : S ⟶ (U F k).toScheme :=
  IsOpenImmersion.lift (u F k) (s F k) (markRange_awayFromOthers F k)

private theorem onOtherComplement_fac : onOtherComplement F k ≫ u F k = s F k :=
  IsOpenImmersion.lift_fac _ _ _

private theorem onOtherComplement_cartesian : IsPullback (onOtherComplement F k) (𝟙 _) (u F k) (s F k) :=
  IsOpenImmersion.isPullback_lift_id _ _ _

private theorem otherMarkIdeal_comap_top (i : Fin n) (hi : i ≠ k) :
    (F.prestable.marks i).ker.comap (u F k) = ⊤ := by
  let : IsClosedImmersion (F.prestable.marks i) := stableMarked_section_isClosedImmersion F i
  rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap]
  apply SetLike.coe_injective
  simp only [Closeds.coe_preimage, Scheme.Hom.support_ker,
    (F.prestable.marks i).isClosedEmbedding.isClosed_range.closure_eq, Closeds.coe_bot]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  change (u F k) x ∈ Set.range (F.prestable.marks i) at hx
  exact x.property (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩)

private theorem comap_finset_product {X Y : Scheme.{0}} (f : X ⟶ Y) {J : Type}
    (s : Finset J) (I : J → Y.IdealSheafData) :
    (∏ j ∈ s, I j).comap f = ∏ j ∈ s, (I j).comap f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Scheme.IdealSheafData.comap_top _
  | insert j t hj h => simp [Finset.prod_insert hj, idealSheafComap_mul, h]

/-- Away from the other genuine sections the actual marking divisor is
literally the remaining section's defining ideal. -/
theorem actualMarkingDivisor_comap_openAwayFromOtherMarks :
    (D F).comap (u F k) = (s F k).ker.comap (u F k) := by
  classical
  unfold D actualStableMarkingDivisorIdeal
  rw [comap_finset_product]
  apply Finset.prod_eq_single k
  · intro i _ hi
    exact otherMarkIdeal_comap_top F k i hi
  · exact fun h => (h (Finset.mem_univ _)).elim

private theorem actualMarkingDivisorIdeal_le_sectionIdeal : D F ≤ (s F k).ker := by
  apply Scheme.IdealSheafData.le_def.mpr
  intro V
  rw [actualStableMarkingDivisorIdeal_affine]
  exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ k))

/-- Pulling back the true negative marked divisor to the original kth
section gives its intrinsic tautological cotangent. -/
def actualMarkingDivisorIdealModule_pullback_markedCotangentIso :
    (Scheme.Modules.pullback (s F k)).obj (actualStableMarkingIdealModule F) ≅
      markedCotangent F k := by
  let t := onOtherComplement F k
  let j := u F k
  let σ := s F k
  let i := (D F).subschemeι
  let : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F k
  have ht : t ≫ j = σ := onOtherComplement_fac F k
  let : IsClosedImmersion (t ≫ j) := ht.symm ▸ inferInstanceAs (IsClosedImmersion σ)
  let : IsClosedImmersion t := IsClosedImmersion.of_comp t j
  let b := IsClosedImmersion.lift i σ (by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact actualMarkingDivisorIdeal_le_sectionIdeal F k)
  have hb : b ≫ i = σ := IsClosedImmersion.lift_fac _ _ _
  have hl : t ≫ j = b ≫ i := ht.trans hb.symm
  have hr : t ≫ j = 𝟙 S ≫ σ := ht.trans (Category.id_comp _).symm
  have hσCart : IsPullback t (𝟙 S) j σ := onOtherComplement_cartesian F k
  have hker : t.ker = σ.ker.comap j := by
    rw [← hσCart.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
      Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  have hDcart : IsPullback t b j i := by
    apply isPullback_of_isClosedImmersion t i b j hl
    rw [Scheme.IdealSheafData.ker_subschemeι, actualMarkingDivisor_comap_openAwayFromOtherMarks, hker]
  let cD := beta i t j b hl
  let cσ := beta σ t j (𝟙 S) hr
  let : IsIso cD := openBeta_isIso _ _ _ _ hl hDcart
  let : IsIso cσ := openBeta_isIso _ _ _ _ hr hσCart
  change (Scheme.Modules.pullback σ).obj (ideal i) ≅ (Scheme.Modules.pullback σ).obj (ideal σ)
  let e := Scheme.Modules.pullbackComp t j ≪≫ Scheme.Modules.pullbackCongr ht
  exact (e.app (ideal i)).symm ≪≫ (Scheme.Modules.pullback t).mapIso (asIso cD ≪≫ (asIso cσ).symm) ≪≫
    e.app (ideal σ)

/-- Restricting the true marked twist to its kth section identifies it
with Hom out of the actual tautological cotangent on the base. -/
def actualMarkedLogarithmicTwist_restrictToSectionIso [IsLocallyNoetherian S]
    (M : (X F).Modules) :
    (Scheme.Modules.pullback (s F k)).obj (actualStableMarkedLogarithmicTwist F M) ≅
      WP.Geometry.ModuleHomSheaf.homSheaf S (markedCotangent F k)
        ((Scheme.Modules.pullback (s F k)).obj M) := by
  let σ := s F k
  let θ := WP.Geometry.ModuleHomSheaf.Pullback.comparison σ (actualStableMarkingIdealModule F) M
  let : IsIso θ := actualStableMarkedLogarithmicTwist_homComparison_isIso F σ M
  exact asIso θ ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso S
    (actualMarkingDivisorIdealModule_pullback_markedCotangentIso F k) (Iso.refl _)

/-- The actual positive marked divisor restricts to the dual of the
original tautological cotangent at the given section. -/
def actualStableMarkingDivisorLine_restrictToSectionIso [IsLocallyNoetherian S] :
    (Scheme.Modules.pullback (s F k)).obj (actualStableMarkingDivisorLine F) ≅
      WP.Geometry.ModuleHomSheaf.homSheaf S (markedCotangent F k) (unit S) :=
  actualMarkedLogarithmicTwist_restrictToSectionIso F k (unit (X F)) ≪≫
    WP.Geometry.ModuleHomSheaf.Pullback.homIso S (Iso.refl _)
      (WP.Geometry.ModuleHomSheaf.UnitPullback.unitPullbackIso (s F k))

end WP.AlgebraicGeometry.MarkedCurves
