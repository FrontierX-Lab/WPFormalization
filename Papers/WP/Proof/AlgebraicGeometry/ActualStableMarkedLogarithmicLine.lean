import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedLogarithmicTwist

/-! The logarithmic marking divisor defines the actual locally free line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal

namespace WP.AlgebraicGeometry.MarkedCurves

private def restrictModulesToSubopen {X : Scheme.{0}} (M : X.Modules)
    {U V : X.Opens} (h : V ≤ U) :
    M.restrict V.ι ≅ (Scheme.Modules.restrictFunctor (X.homOfLE h)).obj (M.restrict U.ι) :=
  (Scheme.Modules.restrictFunctorCongr (Scheme.homOfLE_ι X h).symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).app M

set_option maxHeartbeats 850000 in
-- The actual local generators are formed from the supplied unit frames.
private theorem locallyFree_of_unitFrames {X : Scheme.{0}} (M : X.Modules)
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unit U.toScheme)) :
    M.IsLocallyFree := by
  classical
  choose W hW e using h
  have hcover : iSup W = ⊤ := by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hW x⟩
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

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

private abbrev X := F.prestable.curve

/-- The logarithmic line of the genuine effective marked divisor. -/
def actualStableMarkingDivisorLine : (X F).Modules :=
  actualStableMarkedLogarithmicTwist F (unit (X F))

/-- On an affine refinement at every point of the original total curve,
the actual logarithmic marking line has one free generator. -/
theorem actualStableMarkingDivisorLine_locally [IsLocallyNoetherian S] (x : X F) :
    ∃ (U : (X F).affineOpens), x ∈ U.val ∧
      Nonempty ((actualStableMarkingDivisorLine F).restrict U.val.ι ≅ unit U.val.toScheme) := by
  obtain ⟨U, hx, ⟨e⟩⟩ := actualStableMarkedLogarithmicTwist_locally F (unit (X F)) x
  exact ⟨U, hx, ⟨e ≪≫ Scheme.Modules.restrictUnitIso U.val.ι⟩⟩

/-- The actual (\mathcal O(\sum_i \sigma_i)) is a locally free line on
the original total curve, recovered from its true divisor ideal. -/
theorem actualStableMarkingDivisorLine_locallyFree [IsLocallyNoetherian S] :
    (actualStableMarkingDivisorLine F).IsLocallyFree := by
  apply locallyFree_of_unitFrames
  intro x
  obtain ⟨U, hx, e⟩ := actualStableMarkingDivisorLine_locally F x
  exact ⟨U.val, hx, e⟩

/-- Intersect the actual Cartier and line frames on the original curve.
The logarithmic twist retains one free generator on those opens. -/
theorem actualStableMarkedLogarithmicTwist_rankOneFrames
    (M : (X F).Modules)
    (h : ∀ x : X F, ∃ U : (X F).Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unit U.toScheme))
    (x : X F) :
    ∃ V : (X F).Opens, x ∈ V ∧
      Nonempty ((actualStableMarkedLogarithmicTwist F M).restrict V.ι ≅ unit V.toScheme) := by
  obtain ⟨U, hxU, ⟨eU⟩⟩ := actualStableMarkedLogarithmicTwist_locally_over_any_base F M x
  obtain ⟨W, hxW, ⟨eW⟩⟩ := h x
  let V := U.val ⊓ W
  let N := actualStableMarkedLogarithmicTwist F M
  have hVU : V ≤ U.val := inf_le_left
  have hVW : V ≤ W := inf_le_right
  let j := (X F).homOfLE hVU
  let k := (X F).homOfLE hVW
  exact ⟨V, ⟨hxU, hxW⟩, ⟨restrictModulesToSubopen N hVU ≪≫
    (Scheme.Modules.restrictFunctor j).mapIso eU ≪≫
    (restrictModulesToSubopen M hVU).symm ≪≫
    restrictModulesToSubopen M hVW ≪≫ (Scheme.Modules.restrictFunctor k).mapIso eW ≪≫
    Scheme.Modules.restrictUnitIso k⟩⟩

/-- The marked logarithmic twist of an original rank-one line is
locally free on the original stable curve. -/
theorem actualStableMarkedLogarithmicTwist_rankOneLocallyFree
    (M : (X F).Modules)
    (h : ∀ x : X F, ∃ U : (X F).Opens, x ∈ U ∧ Nonempty (M.restrict U.ι ≅ unit U.toScheme)) :
    (actualStableMarkedLogarithmicTwist F M).IsLocallyFree :=
  locallyFree_of_unitFrames _ (actualStableMarkedLogarithmicTwist_rankOneFrames F M h)

end WP.AlgebraicGeometry.MarkedCurves
