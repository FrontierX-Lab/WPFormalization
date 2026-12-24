import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal

/-! Local frames of the actual sheaf of the Cartier marking ideal. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
  (k : Fin n)

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- Around every point on the original family the actual ideal sheaf of a
marked section is trivialized by multiplication by its Cartier generator. -/
theorem actualStableMarkedCartierSheaf_locallyTrivial_over_any_base (x : F.prestable.curve) :
    ∃ (U : F.prestable.curve.affineOpens), x ∈ U.val ∧
      Nonempty ((ideal (F.prestable.marks k)).restrict U.val.ι ≅ unit U.val.toScheme) := by
  let X := F.prestable.curve
  let σ := F.prestable.marks k
  let : IsClosedImmersion σ := stableMarked_section_isClosedImmersion F k
  obtain ⟨U, r, hx, hr, hReg⟩ := actualStableMarkedIdeal_effectiveCartier_over_any_base F k x
  let j := U.val.ι
  let W : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : X.affineOpens := ⟨j ''ᵁ W, W.2.image_of_isOpenImmersion j⟩
  have hV : V = U := Subtype.ext ((j.image_top_eq_opensRange).trans U.val.opensRange_ι)
  have hP : ∃ z : Γ(X, V.val), σ.ker.ideal V = Ideal.span {z} ∧
      z ∈ nonZeroDivisorsRight Γ(X, V.val) := by
    rw [hV]
    exact ⟨r, hr, hReg⟩
  obtain ⟨z, hz, hReg⟩ := hP
  let e := (j.appIso (⊤ : U.val.toScheme.Opens)).symm.commRingCatIsoToRingEquiv
  let q := e.symm z
  have hq : (σ.ker.comap j).ideal W = Ideal.span {q} := by
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (σ.ker.ideal V).comap e.toRingHom = _
    rw [hz]
    exact span_comap_equiv e z
  have hRight : IsRightRegular q := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr (by
    intro d hd
    apply e.injective
    rw [map_zero]
    apply hReg (e d)
    rw [← e.apply_symm_apply z, ← map_mul, hd, map_zero])
  have hRegular : IsRegular q := ⟨hRight.left_of_commute (fun _ => Commute.all _ _), hRight⟩
  exact ⟨U, hx, ⟨(principalChartKernelIso σ j q hq hRegular).symm⟩⟩

set_option maxHeartbeats 1900000 in
-- The actual local chart expressions retain their full scheme and module data.
/-- The actual Cartier ideal sheaf of each original marked stable family
is a locally free line on its original total space. -/
theorem actualStableMarkedCartierSheaf_locallyFree_over_any_base :
    (ideal (F.prestable.marks k)).IsLocallyFree := by
  classical
  let X := F.prestable.curve
  let M := ideal (F.prestable.marks k)
  choose U hU e using fun x : X => actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F k x
  let W : X → X.Opens := fun x => (U x).val
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let overFrame (x : X) : M.over (W x) ≅ (unit X).over (W x) :=
    (Scheme.Modules.overEquiv (W x)).fullyFaithfulFunctor.preimageIso
      ((Scheme.Modules.overFunctorEquiv (W x)).app M ≪≫ (e x).some ≪≫
        (Scheme.Modules.restrictUnitIso (W x).ι).symm ≪≫
        ((Scheme.Modules.overFunctorEquiv (W x)).app (unit X)).symm)
  let freeOne (x : X) : SheafOfModules.free (R := X.ringCatSheaf.over (W x)) PUnit ≅ M.over (W x) :=
    coproductUniqueIso (fun _ : PUnit => SheafOfModules.unit (X.ringCatSheaf.over (W x))) ≪≫
      (overFrame x).symm
  let q : SheafOfModules.LocalGeneratorsData M :=
    { I := X
      X := W
      coversTop := (Opens.coversTop_iff X W).mpr hcover
      generators x := (SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom }
  have hq : q.IsLocallyFreeData := by
    constructor
    intro x
    change IsIso (((SheafOfModules.free.generatingSections PUnit).ofEpi (freeOne x).hom).π)
    rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
    erw [Category.id_comp]
    exact (freeOne x).isIso_hom
  exact q.isLocallyFree


section LocallyNoetherian

variable {S : Scheme.{0}} [IsLocallyNoetherian S] {g n : ℕ}
  (F : StableMarkedCurveFamily S g n) (k : Fin n)

set_option linter.unusedSectionVars false in
/-- The historical type retains its explicit Noetherian instance. -/
theorem actualStableMarkedCartierSheaf_locallyTrivial
    (x : F.prestable.curve) :
    ∃ (U : F.prestable.curve.affineOpens), x ∈ U.val ∧
      Nonempty ((ideal (F.prestable.marks k)).restrict U.val.ι ≅ unit U.val.toScheme) :=
  actualStableMarkedCartierSheaf_locallyTrivial_over_any_base F k x

set_option linter.unusedSectionVars false in
/-- The historical type retains its explicit Noetherian instance. -/
theorem actualStableMarkedCartierSheaf_locallyFree :
    (ideal (F.prestable.marks k)).IsLocallyFree := by
  classical
  exact actualStableMarkedCartierSheaf_locallyFree_over_any_base F k

end LocallyNoetherian

end WP.AlgebraicGeometry.MarkedCurves
