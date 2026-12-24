import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedCoordinates

/-! Every ground point of a localization has a parameter in the correct open domain. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ThreePatchBase
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked

open ComplexEtale StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
local notation "axis" => lineStructureMorphism ℂ
local notation "model" => globalFourMarkedStableFamily ℂ
local notation "X" => projectiveLine ℂ

open OriginalMarkedCartier
local notation "A" => Spec (CommRingCat.of (markedBaseRing ℂ))
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
local notation "baseMap" => Spec.map (CommRingCat.ofHom
  (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))

theorem ground (i : Fin 3) : patch ℂ i ≫ axis = baseMap ≫ actualOnePointNormalizedChartGround := by
  fin_cases i <;> dsimp [patch,openPatch] <;>
    simp only [Category.assoc,P1AffineSymmetries.reflection_ground,linePolynomialChart_ground,
      ← markedBaseIso_inv_base]

def coordinates (i : Fin 3) : LocalChart (patch ℂ i ≫ axis) 1 where
  projection := baseMap ≫ OneMarked.affineIso.hom
  etale := by
    let _ := open_base
    infer_instance
  base := by rw [Category.assoc,OneMarked.affineIso_over,ground]
  point := point
  domain := locus
  isOpen := locus_open
  analytic := point_analytic
  section_eq := fun z hz => by rw [← Category.assoc,point_over z hz,OneMarked.atPoint_affineIso]

theorem value_ne_one (s : Point (A)) (x : Model 1) (hs : s ≫ baseMap = OneMarked.atPoint x) :
    x ∈ locus := by
  have hm := congrArg CommRingCat.Hom.hom (Spec.map_injective (show
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)) ≫
      Spec.preimage s) = Spec.map
        (CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0))) from by
    rw [Spec.map_comp,Spec.map_preimage]
    exact hs))
  have e : IsUnit (algebraMap (Polynomial ℂ) (markedBaseRing ℂ) (Polynomial.X - 1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have h := e.map (Spec.preimage s).hom
  change IsUnit ((CommRingCat.ofHom (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)) ≫
    Spec.preimage s).hom (Polynomial.X - 1)) at h
  rw [hm] at h
  change IsUnit (Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0) (Polynomial.X - 1)) at h
  simpa [isUnit_iff_ne_zero,sub_ne_zero,locus] using h

theorem read_point (i : Fin 3) (s : Point (A)) (hs : s ≫ patch ℂ i ≫ axis = 𝟙 _) :
    (coordinates i).read s ∈ locus ∧ point ((coordinates i).read s) = s := by
  have h : s ≫ baseMap = OneMarked.atPoint ((coordinates i).read s) := by
    apply (cancel_mono OneMarked.affineIso.hom).mp
    rw [OneMarked.atPoint_affineIso, Category.assoc]
    exact (param_coord (w := s ≫ (coordinates i).projection)
      (by rw [Category.assoc,(coordinates i).base, hs])).symm
  have hu := value_ne_one _ _ h
  let _ := open_base
  exact ⟨hu, (cancel_mono (baseMap)).mp ((point_over _ hu).trans h.symm)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
