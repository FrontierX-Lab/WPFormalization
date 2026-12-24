import Papers.WP.Proof.Geometry.ActualFourMarkedInfinityCanonicalFrames
import Papers.WP.Proof.Geometry.ActualFourMarkedNodeCanonicalFrame
import Papers.WP.Proof.Geometry.ActualFourMarkedLocalStableCanonicalLine
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAtlasSchemeIso
import Batteries.Tactic.OpenPrivate

/-! The actual stable-family canonically defined coefficient module can be
read in the original three affine frames of each original marked conic. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.MarkedCurves WP.Geometry.OriginalMarkedCartier
open WP.Geometry.GlobalStability

namespace WP.Geometry.GlobalConormal

open private canonicalFrames in actualStableCanonicalModuleLine_arbitraryBase

variable (K : Type) [Field K]

private abbrev Y := ProjectiveMarkedSmoothing.Family K
private abbrev q := ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom

private theorem originalCanonicalNativeCover (y : Y K) :
    ∃ j, y ∈ Set.range (nativeChart K j) := by
  have h : y ∈ (⨆ j, familyChart K j) := by rw [familyCharts_cover K]; trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h
  refine ⟨j, ?_⟩
  change y ∈ (nativeChart K j).opensRange
  rwa [nativeChart_range]

/-- The original native atlas uses the actual affine canonical module in
each original chart, with the original relative structure map. -/
def actualFourMarkedCanonicalNativeFrames (y : Y K) :
    ActualRelativeCanonicalModuleFrame (q K) y := by
  let j := (originalCanonicalNativeCover K y).choose
  let M (i : Fin 3) :=
    y ∈ Set.range (nativeChart K i) → ActualRelativeCanonicalModuleFrame (q K) y
  have h₀ : M 0 := actualFourMarkedInfinityCanonicalOrientedFrame K false y
  have h₁ : M 1 := actualFourMarkedInfinityCanonicalOrientedFrame K true y
  have h₂ : M 2 := actualFourMarkedNodeCanonicalOrientedFrame K y
  let select (a : Fin 3) : M a := by
    refine Fin.cases (motive := M) h₀ ?_ a
    intro b
    refine Fin.cases (motive := fun k => M k.succ) h₁ ?_ b
    intro c
    refine Fin.cases (motive := fun k => M k.succ.succ) h₂ ?_ c
    intro d
    exact d.elim0
  exact select j (originalCanonicalNativeCover K y).choose_spec

private abbrev F (i : Fin 3) := changedFourMarkedStableFamily K (localBase K i)

private theorem separated_of_proper_affineBase {R : Type} [CommRing R] {X : Scheme.{0}}
    (p : X ⟶ Spec (CommRingCat.of R)) [IsProper p] : X.IsSeparated := by
  constructor
  rw [← terminal.comp_from p]
  infer_instance

local instance : (Y K).IsSeparated := by
  let : IsProper (ProjectiveMarkedSmoothing.structureMorphism K) :=
    ProjectiveMarkedSmoothing.structureMorphism_proper K
  let : IsProper (q K) := inferInstanceAs (IsProper
    (ProjectiveMarkedSmoothing.structureMorphism K ≫ (markedBaseIso K).hom))
  exact separated_of_proper_affineBase (q K)

/-- The actual stable canonical module on the original affine base chart
is identified with the atlas of the original three affine module frames. -/
def actualFourMarkedStableCanonicalNativeAtlasIso (i : Fin 3) :
    (Scheme.Modules.pullback (actualFourMarkedCanonicalLocalIso K i).hom).obj
        (actualStableCanonicalModuleLine_arbitraryBase (F K i)) ≅
      actualCanonicalModuleAtlasLine (actualFourMarkedCanonicalNativeFrames K) := by
  let T := F K i
  let : IsProper T.prestable.projection := T.prestable.proper
  let : (Changed K (localBase K i)).IsSeparated := by
    change T.prestable.curve.IsSeparated
    exact separated_of_proper_affineBase T.prestable.projection
  exact actualCanonicalModuleAtlasLine_familyIso (actualFourMarkedCanonicalLocalIso K i)
    (actualFourMarkedCanonicalLocalIso_ground K i) (canonicalFrames T)
    (actualFourMarkedCanonicalNativeFrames K)

end WP.Geometry.GlobalConormal
