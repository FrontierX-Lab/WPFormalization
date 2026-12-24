import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedTransition

/-! Extract the three patch coordinates and a common parameter from a geometric arrow. -/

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

open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.SectionConormal
open Pieces
variable {i j : Index copies} {x y : Model 1}

local notation "J" => Scheme.Modules.pullbackComp
local notation "morph" => commonToLine ℂ
local notation "piece" => GlobalConormal.commonBaseMap ℂ
local notation "K₀" => ThreePatchBase.Common ℂ

open SmoothParameterChanges

local notation "B" => SmoothParameterChanges.BaseRing ℂ


theorem overlap_point (d : which i ≠ which j)
    (h : parameter i x = parameter j y) :
    ∃ z : Point (K₀), z ≫ piece (which i) = point x ∧ z ≫ piece (which j) = point y :=
  let e := affine_overlap_isPullback ℂ _ _ d
  ⟨e.lift _ _ h, e.lift_fst _ _ h,e.lift_snd _ _ h⟩

def ev (z : Point (K₀)) : (B) →+* ℂ := (Spec.preimage z).hom

theorem ev_regular (z : Point (K₀)) (b : B) :
    complexPointEval z ((Scheme.ΓSpecIso (CommRingCat.of (B))).inv b) = ev z b := by
  unfold complexPointEval
  have h : z.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (B))).hom ≫ Spec.preimage z := by
    rw [← Scheme.ΓSpecIso_naturality, Spec.map_preimage]
  rw [h]
  change ((Scheme.ΓSpecIso (CommRingCat.of (B))).inv ≫
    (Scheme.ΓSpecIso (CommRingCat.of (B))).hom ≫ Spec.preimage z) b = _
  rw [Iso.inv_hom_id_assoc]
  rfl

theorem param_value (z : Point (K₀)) (k : Fin 3)
    (hz : z ≫ piece k = point x) (hx : x ∈ locus) :
    ev z (parameterValue ℂ k) = x 0 := by
  have h : z ≫ piece k ≫ baseMap = OneMarked.atPoint x := by
    rw [← Category.assoc,hz,point_over x hx]
  have e : (ev z).comp (specialization ℂ k) =
      Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0) := by
    rw [← markedRingMap_comp]
    refine congrArg CommRingCat.Hom.hom (Spec.map_injective
      (a₁ := CommRingCat.ofHom ((ev z).comp ((markedRingMap ℂ k).comp
        (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)))))
      (a₂ := CommRingCat.ofHom (Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0))) ?_)
    change Spec.map ((CommRingCat.ofHom (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)) ≫
      CommRingCat.ofHom (markedRingMap ℂ k)) ≫ Spec.preimage z) = _
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp]
    exact h
  simpa using DFunLike.congr_fun e Polynomial.X

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
