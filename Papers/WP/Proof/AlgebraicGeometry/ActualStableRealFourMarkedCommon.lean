import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFourMarkedMetric

/-! The common parameter evaluated on ordinary complex points. -/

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


theorem common_point (t : ℂ) (h : t ≠ 0) (h' : t ≠ 1) :
    ∃ z : Point (K₀), baseValue z = t ∧
      ∀ c : ℂ, ev z (coefficientMap ℂ c) = c := by
  let e := Polynomial.eval₂RingHom (RingHom.id ℂ) t
  have hv : IsUnit (e (Polynomial.X * (Polynomial.X - 1) : Polynomial ℂ)) := by
    simpa [e, isUnit_iff_ne_zero] using mul_ne_zero h (sub_ne_zero.mpr h')
  let q : (B) →+* ℂ := IsLocalization.Away.lift _ hv
  let z := Spec.map (CommRingCat.ofHom q)
  have eq : ev z = q := by unfold ev z; rw [Spec.preimage_map]; rfl
  have he (b : Polynomial ℂ) : ev z (SmoothBaseP1.parameterMap ℂ b) = e b := by
    rw [eq]
    exact IsLocalization.Away.lift_eq _ hv b
  refine ⟨z,?_,?_⟩
  · exact (he Polynomial.X).trans (by simp [e])
  · intro c
    exact (he (Polynomial.C c)).trans (by simp [e])

theorem specializes (z : Point (K₀)) (hc : ∀ c : ℂ, ev z (coefficientMap ℂ c) = c)
    (k : Fin 3) (hx : x ∈ locus) (h : ev z (parameterValue ℂ k) = x 0) :
    z ≫ piece k = point x := by
  let _ := open_base
  apply (cancel_mono (baseMap)).mp
  rw [Category.assoc, point_over x hx]
  have he : (ev z).comp (specialization ℂ k) =
      Polynomial.eval₂RingHom (RingHom.id ℂ) (x 0) := by
    apply Polynomial.ringHom_ext'
    · ext c
      simp [hc]
    · simpa using h
  rw [← markedRingMap_comp] at he
  have hh := congrArg (fun f : Polynomial ℂ →+* ℂ => Spec.map (CommRingCat.ofHom f)) he
  change Spec.map ((CommRingCat.ofHom (algebraMap (Polynomial ℂ) (markedBaseRing ℂ)) ≫
    CommRingCat.ofHom (markedRingMap ℂ k)) ≫ Spec.preimage z) = _ at hh
  rw [Spec.map_comp, Spec.map_preimage, Spec.map_comp] at hh
  exact hh

end WP.AlgebraicGeometry.MarkedCurves.StableReal.FourMarked
