import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionGluing
import Papers.WP.Proof.AlgebraicGeometry.ActualGlobalUnitSectionPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjPreimage

/-! Original unit-source sections agree with degree-one sections of
their actual Zariski frame atlas, including vanishing after any
genuine pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf

variable {X : Scheme.{0}} {ι : Type} (M : X.Modules)
  (O : ι → X.Opens) (F : ∀ i, M.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
  (hO : iSup O = ⊤)

private abbrev u (i j : ι) : Γ(X, O i ⊓ O j) := actualOpenFrameTransition O F i j
private abbrev L := actualZariskiGluedLine O (fun i j ↦ u M O F i j ^ (1 : ℕ))

private def degreeOneAtlasIso : M ≅ L M O F :=
  actualRankOneCoordinatesIso O F hO ≪≫
    eqToIso (congrArg (actualZariskiGluedLine O) (funext₂ (fun i j ↦ (pow_one (u M O F i j)).symm)))

/-- The exact degree-one section corresponding to the whole original
unit-source morphism in its chosen genuine covering atlas. -/
def actualFramedDegreeOneSection (t : unit X ⟶ M) :
    actualZariskiLinePowerSections O (u M O F) 1 :=
  actualGlobalUnitSectionEquiv (L M O F) (t ≫ (degreeOneAtlasIso M O F hO).hom)

/-- A nonzero whole original morphism gives a nonzero genuine degree-one section. -/
theorem actualFramedDegreeOneSection_nonzero (t : unit X ⟶ M) (ht : t ≠ 0) :
    actualFramedDegreeOneSection M O F hO t ≠ 0 := by
  intro h
  apply ht
  have he : t ≫ (degreeOneAtlasIso M O F hO).hom = 0 :=
    (actualGlobalUnitSectionEquiv (L M O F)).injective (h.trans (by rfl))
  apply (cancel_mono (degreeOneAtlasIso M O F hO).hom).mp
  simpa only [zero_comp] using he

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1700000 in
-- Read the whole genuine pullback of the section in each original degree-one frame.
/-- If the original unit-source morphism pulls back to zero, so does
its exact degree-one frame coefficient section. -/
theorem actualFramedDegreeOneSection_pullback_zero
    {Y : Scheme.{0}} (p : Y ⟶ X) (t : unit X ⟶ M)
    (ht : (Scheme.Modules.pullback p).map t = 0) :
    actualZariskiLinePowerSections_pullback O (u M O F) p 1
      (actualFramedDegreeOneSection M O F hO t) = 0 := by
  let α := degreeOneAtlasIso M O F hO
  let t₁ := t ≫ α.hom
  let z := actualFramedDegreeOneSection M O F hO t
  let E := actualZariskiLinePower_pullbackIso O F p hO 1
  let A := Scheme.Modules.pullbackPushforwardAdjunction p
  let θ := A.homEquiv _ _ E.hom
  have ht₁ : (Scheme.Modules.pullback p).map t₁ = 0 := by
    rw [Functor.map_comp, ht, zero_comp]
  have hΘ : t₁ ≫ θ = 0 := by
    rw [← A.homEquiv_naturality_left t₁ E.hom, ht₁, zero_comp,
      Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
  have hZ : θ.app (⊤ : X.Opens) z = 0 := by
    change Scheme.Modules.Hom.app (t₁ ≫ θ) (⊤ : X.Opens) (1 : Γ(X, ⊤)) = 0
    rw [hΘ]
    rfl
  apply Subtype.ext
  funext i
  change p.app ((⊤ : X.Opens) ⊓ O i) (z.val i) = 0
  have he := actualZariskiLinePower_pullbackIso_adjoint_coefficient O F p hO 1 z i
  change (θ.app (⊤ : X.Opens) z).val i = _ at he
  rw [hZ] at he
  exact he.symm

set_option maxHeartbeats 1100000 in
-- The original degree-one nonvanishing open has empty actual inverse image.
/-- An actual zero of the original unit-source morphism is absent
from the nonvanishing open of the genuine degree-one section. -/
theorem actualFramedDegreeOneSection_not_mem_nonvanishing_of_pullback_zero
    {Y : Scheme.{0}} (p : Y ⟶ X) (t : unit X ⟶ M)
    (ht : (Scheme.Modules.pullback p).map t = 0) (y : Y) :
    p y ∉ actualZariskiLinePowerSections_nonvanishing O (u M O F)
      (actualFramedDegreeOneSection M O F hO t) := by
  let z := actualFramedDegreeOneSection M O F hO t
  intro hy
  have hp : y ∈ p ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u M O F) z := hy
  rw [← actualZariskiLinePowerSections_nonvanishing_pullback O (u M O F) p z,
    actualFramedDegreeOneSection_pullback_zero M O F hO p t ht] at hp
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hp
  change y ∈ Y.basicOpen (0 : Γ(Y, (⊤ : Y.Opens) ⊓ p ⁻¹ᵁ O i)) at hi
  simp [Scheme.basicOpen_zero] at hi

end WP.AlgebraicGeometry.MarkedCurves
