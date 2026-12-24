import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionIdealComplement

/-! A genuine section of an original line gives a section of its actual
closed Cartier twist. The new section vanishes on the actual divisor
and remains nonzero when the divisor complement is dense. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

set_option maxHeartbeats 1400000 in
-- The actual evaluation map is the adjunct of the actual pullback unit identification.
/-- The inclusion of the defining ideal pulls back to zero on its
own genuine closed scheme. -/
theorem actualClosedIdeal_pullbackInclusion_on_scheme_zero
    {X D : Scheme.{0}} (d : D ⟶ X) :
    (Scheme.Modules.pullback d).map (inclusion d) = 0 := by
  let F := Scheme.Modules.pullback d
  let A := Scheme.Modules.pullbackPushforwardAdjunction d
  let U := unitPullbackIso d
  apply (cancel_mono U.hom).mp
  rw [zero_comp]
  apply (A.homEquiv (ideal d) (unit D)).injective
  have hEv : A.homEquiv (unit X) (unit D) U.hom = evaluation d := Equiv.apply_symm_apply _ _
  have hZero : A.homEquiv (ideal d) (unit D) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  rw [hZero, Adjunction.homEquiv_naturality_left, hEv]
  exact inclusion_evaluation d

/-- An actual section included into the closed-divisor twist vanishes
after pullback to every genuine point or scheme mapping into the divisor. -/
theorem actualClosedDivisorTwist_section_pullback_zero
    {X D Y : Scheme.{0}} (d : D ⟶ X) (a : Y ⟶ D)
    {M : X.Modules} (s : unit X ⟶ M) :
    (Scheme.Modules.pullback (a ≫ d)).map (inclusion d ≫ s) = 0 := by
  let E := Scheme.Modules.pullbackComp a d
  have h : (Scheme.Modules.pullback d).map (inclusion d ≫ s) = 0 := by
    rw [Functor.map_comp, actualClosedIdeal_pullbackInclusion_on_scheme_zero, zero_comp]
  apply (cancel_epi (E.hom.app (ideal d))).mp
  rw [comp_zero, ← E.hom.naturality]
  change (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback d).map (inclusion d ≫ s)) ≫ _ = _
  rw [h, Functor.map_zero, zero_comp]

set_option maxHeartbeats 1500000 in
-- Compare the section on the actual dense open where the kernel inclusion is a unit.
/-- The original nonzero section survives the twist by a genuine
closed divisor with dense quasi-compact complement. -/
theorem actualClosedDivisorTwist_section_nonzero
    {X D : Scheme.{0}} [IsReduced X] (d : D ⟶ X) [IsClosedImmersion d]
    [QuasiCompact (actualSectionComplement d).ι]
    (hDense : Dense (actualSectionComplement d : Set X))
    {M : X.Modules} {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (s : unit X ⟶ M) (hs : s ≠ 0) :
    inclusion d ≫ s ≠ 0 := by
  intro h
  let j := (actualSectionComplement d).ι
  let F := Scheme.Modules.pullback j
  let _ : IsIso (F.map (inclusion d)) :=
    actualSectionIdeal_pullbackInclusion_off_range_isIso d j (by
      change Disjoint (Set.range (actualSectionComplement d).ι) (Set.range d)
      rw [Scheme.Opens.range_ι]
      exact Set.disjoint_left.mpr fun _ h h' ↦ h h')
  have hF : F.map (inclusion d) ≫ F.map s = 0 := by
    rw [← Functor.map_comp, h, Functor.map_zero]
  have hZero : F.map s = F.map 0 := by
    rw [Functor.map_zero]
    apply (cancel_epi (F.map (inclusion d))).mp
    rwa [comp_zero]
  apply hs
  exact actualDenseOpen_detects_framedModuleMaps (actualSectionComplement d) hDense
    (unit X) M U hU (fun i ↦ (unitPullbackIso (U i).ι).symm) a hZero

/-- The complement of a genuine finite closed part of an integral
field curve of dimension one is dense in the actual curve. -/
theorem actualFiniteClosedCurveComplement_dense
    {K : Type} [Field K] {X D : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType q]
    (d : D ⟶ X) [IsClosedImmersion d] [Finite ↥D]
    (hDim : topologicalKrullDim X = 1) :
    Dense (actualSectionComplement d : Set X) := by
  apply (actualSectionComplement d).isOpen.dense
  by_contra h
  let _ : Surjective d := ⟨fun x ↦ by
    by_contra hx
    exact h ⟨x, hx⟩⟩
  let _ : IsIso d := isIso_of_isClosedImmersion_of_surjective d
  let _ : JacobsonSpace ↥D := LocallyOfFiniteType.jacobsonSpace (d ≫ q)
  let _ : DiscreteTopology ↥D := inferInstance
  have hDimD : topologicalKrullDim D = topologicalKrullDim X :=
    IsHomeomorph.topologicalKrullDim_eq _ d.homeomorph.isHomeomorph
  have hSmall := topologicalKrullDim_zero_of_discreteTopology ↥D
  rw [hDimD, hDim] at hSmall
  norm_num at hSmall

/-- A nonzero original section of a line on a genuine proper integral
curve survives twisting by a finite Cartier divisor and vanishes on
the entire actual divisor. -/
theorem actualFiniteClosedCurveTwist_section_nonzero_and_vanishes
    {K : Type} [Field K] {X D : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (d : D ⟶ X) [IsClosedImmersion d] [Finite ↥D]
    (hDim : topologicalKrullDim X = 1)
    {M : X.Modules} {ι : Type} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, unit (U i).toScheme ≅ (Scheme.Modules.pullback (U i).ι).obj M)
    (s : unit X ⟶ M) (hs : s ≠ 0) :
    inclusion d ≫ s ≠ 0 ∧ (Scheme.Modules.pullback d).map (inclusion d ≫ s) = 0 := by
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
  let _ : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let _ : IsNoetherian X := ⟨⟩
  let _ : NoetherianSpace ↥(actualSectionComplement d).toScheme :=
    (actualSectionComplement d).ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact (actualSectionComplement d).ι :=
    ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
  refine ⟨actualClosedDivisorTwist_section_nonzero d
      (actualFiniteClosedCurveComplement_dense q d hDim) U hU a s hs, ?_⟩
  rw [Functor.map_comp, actualClosedIdeal_pullbackInclusion_on_scheme_zero, zero_comp]

end WP.AlgebraicGeometry.MarkedCurves
