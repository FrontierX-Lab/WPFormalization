import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetClassified

/-! Forgetting a universal section on the original arbitrary base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {S T : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0)
    {K : Type} [Field K] [IsAlgClosed K]

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev d := pullback.diagonal (p F)
private abbrev m := stableUnpointedUniversalCanonicalMark F
private abbrev c := stableUnpointedUniversalDiagonalProj_toProduct F

local instance proper : IsProper (p F) := F.prestable.proper

local instance fieldGeometryCurveNoetherian : IsLocallyNoetherian F.prestable.curve :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance fieldGeometryProductNoetherian : IsLocallyNoetherian (pullback (p F) (p F)) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance fieldGeometryCurveSeparated : F.prestable.curve.IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance fieldGeometryProductSeparated : (pullback (p F) (p F)).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from F.prestable.curve) := inferInstance
  rwa [terminal.comp_from] at h

theorem universal_relation (t : pt K ⟶ F.prestable.curve) :
    Relation (actualPullbackUniversalSectionContraction F t)
      ((actualMarkedFamilyOfUniversalSection F t).prestable.marks 0) := by
  let φ := actualPullbackUniversalSectionContraction F t
  let v := actualPullbackUniversalOriginalSection F t
  let o := IsLocalRing.closedPoint K
  intro x z he
  rcases actualPullbackUniversalSectionContraction_fieldGeometry F t with hi|hl
  · let _ : IsIso φ := hi
    exact Or.inl (φ.homeomorph.injective he)
  obtain ⟨L⟩ := hl
  by_cases hx : φ x = v o
  · exact Or.inr ⟨_,L.irreducible,
      congrArg (fun f : pt K ⟶ pullback (q F) t => f o)
        (actualPullbackUniversalSectionContraction_mark F t),hx,he.symm.trans hx⟩
  exact Or.inl (actualIdealDualContraction_fibre_eq_off_support (d F).ker (q F) t x z he
    (fun h => hx ((actualContractionOriginalFieldMark_mem_support_iff (q F) (d F)
      (pullback.diagonal_snd (p F)) t (φ x)).mp h)))

set_option maxRecDepth 5600 in
-- The underlying source and both sections are the actual Cartesian constructions.
theorem universal_step [CharZero K] (h : 2 < 2 * g) (y : pt K ⟶ T)
    (D : StableMarkedCurveFamily T g 1) (t : T ⟶ F.prestable.curve)
    (w : D ⟶ actualMarkedFamilyOfUniversalSection F t) : Step y D := by
  let E := cartesianStableFamily F (p F)
  refine classified D E t (c F) (m F) (stableUnpointedUniversalCanonicalMark_section F)
    w.iso.hom w.hom_over (w.marks 0)
    (actualPullbackUniversalSectionContraction_geometry F t).2.1
    (fun f => actualPullbackUniversalSectionContraction_existsUnique_desc F t f)
    (fun _ _ _ z => universal_relation F z) y ?_
  intro hf
  exact (actualPullbackUniversalSectionContraction_iso_or_unstable F h (y ≫ t)).resolve_right
    (fun hn => hn hf)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
