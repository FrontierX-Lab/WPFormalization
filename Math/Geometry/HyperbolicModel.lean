import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Geometry.Manifold.Instances.Quotient

/-!
# Actual upper-half-plane orbit spaces

This module constructs the orbit space of a subgroup of `SL(2, ℝ)` acting on
Mathlib's actual Poincaré upper half-plane. The topology and measurable structure
are the quotient topology and its Borel sigma algebra. For a discrete subgroup
the orbit space is Hausdorff, locally compact and second countable. If the action
is also free, the projection is a covering and the quotient has complex charts.

These are local object foundations, not a realization of the paper's moduli
spaces or `HyperbolicCurveGeometry`. Finite area, finite topological type, marked
cusps/boundaries, the descended hyperbolic metric, and its geodesics are not
asserted here. The free-action hypothesis concerns the action, not merely the
absence of elliptic elements modulo the center: a subgroup containing `-1`
does not satisfy it. A general `PSL(2, ℝ)` model and its comparison remain open.
-/

noncomputable section

open scoped UpperHalfPlane MatrixGroups
open Topology

namespace WP.Geometry.HyperbolicModel

/-- The actual orbit set `Γ \ ℍ`, rather than an unspecified surface carrier. -/
def OrbitSurface (Γ : Subgroup SL(2, ℝ)) := MulAction.orbitRel.Quotient Γ ℍ

namespace OrbitSurface

variable (Γ : Subgroup SL(2, ℝ))

/-- The subgroup acts on the very same hyperbolic metric used for the orbit
space's covering geometry. -/
theorem isometry_action (γ : Γ) : Isometry (fun z : ℍ => γ • z) :=
  isometry_smul ℍ (γ : SL(2, ℝ))

/-- The same action preserves the actual hyperbolic area `dx dy / y²` upstairs.
This is not a construction of a quotient area or of a Weil--Petersson measure. -/
theorem measurePreserving_action (γ : Γ) :
    MeasureTheory.MeasurePreserving (fun z : ℍ => γ • z)
      MeasureTheory.volume MeasureTheory.volume :=
  MeasureTheory.measurePreserving_smul
    (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℝ))) MeasureTheory.volume

/-- Freeness in `SL(2, ℝ)` really excludes the ineffective central element `-1`.
An arbitrary inverse image of a subgroup of `PSL(2, ℝ)` therefore cannot be used
as a free subgroup without an additional effective-action/lift construction. -/
theorem neg_one_not_mem [IsCancelSMul Γ ℍ] : (-1 : SL(2, ℝ)) ∉ Γ := by
  intro h
  let γ : Γ := ⟨-1, h⟩
  have hfix : γ • UpperHalfPlane.I = UpperHalfPlane.I := by
    apply UpperHalfPlane.ext
    change (((-1 : SL(2, ℝ)) • UpperHalfPlane.I : ℍ) : ℂ) = _
    simp [UpperHalfPlane.coe_specialLinearGroup_apply]
  have heq := congrArg (fun δ : Γ => (δ : SL(2, ℝ)) 0 0)
    (IsCancelSMul.eq_one_of_smul hfix)
  norm_num [γ] at heq

instance : TopologicalSpace (OrbitSurface Γ) :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient Γ ℍ))

/-- The quotient's sigma algebra is specifically its Borel sigma algebra. -/
instance : MeasurableSpace (OrbitSurface Γ) := borel (OrbitSurface Γ)

instance : BorelSpace (OrbitSurface Γ) := ⟨rfl⟩

/-- The orbit projection from the Poincaré upper half-plane. -/
def projection : ℍ → OrbitSurface Γ := Quotient.mk (MulAction.orbitRel Γ ℍ)

theorem projection_surjective : Function.Surjective (projection Γ) := Quotient.mk_surjective

/-- Two representatives define the same point precisely when one is a translate
of the other by the given subgroup. -/
theorem projection_eq_iff (z w : ℍ) :
    projection Γ z = projection Γ w ↔ ∃ γ : Γ, γ • z = w := by
  change Quotient.mk _ z = Quotient.mk _ w ↔ _
  rw [eq_comm, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]

@[simp]
theorem projection_smul (γ : Γ) (z : ℍ) :
    projection Γ (γ • z) = projection Γ z :=
  (projection_eq_iff Γ _ _).mpr ⟨γ⁻¹, inv_smul_smul γ z⟩

theorem isOpenQuotientMap_projection : IsOpenQuotientMap (projection Γ) :=
  MulAction.isOpenQuotientMap_quotientMk

@[fun_prop]
theorem continuous_projection : Continuous (projection Γ) :=
  (isOpenQuotientMap_projection Γ).continuous

@[fun_prop]
theorem measurable_projection : Measurable (projection Γ) :=
  (continuous_projection Γ).measurable

instance : SecondCountableTopology (OrbitSurface Γ) :=
  (isOpenQuotientMap_projection Γ).secondCountableTopology

instance : LocallyCompactSpace (OrbitSurface Γ) :=
  (isOpenQuotientMap_projection Γ).locallyCompactSpace

instance [DiscreteTopology Γ] : T2Space (OrbitSurface Γ) :=
  inferInstanceAs (T2Space (MulAction.orbitRel.Quotient Γ ℍ))

/-- The quotient topology has the expected universal property. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y] (f : OrbitSurface Γ → Y) :
    Continuous f ↔ Continuous (f ∘ projection Γ) :=
  (isOpenQuotientMap_projection Γ).isQuotientMap.continuous_iff

/-- Free discrete subgroup actions give genuine covering maps. -/
theorem projection_isCoveringMap [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] :
    IsCoveringMap (projection Γ) :=
  isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

/-- The charts are constructed from the covering, not supplied as extra data. -/
instance [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : ChartedSpace ℂ (OrbitSurface Γ) :=
  inferInstanceAs (ChartedSpace ℂ (MulAction.orbitRel.Quotient Γ ℍ))

/-- An invariant continuous function on the actual upper half-plane descends to
the actual orbit surface. -/
def descend {Y : Type*} (f : ℍ → Y) (hf : ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z) :
    OrbitSurface Γ → Y :=
  Quotient.lift f (by
    intro z w h
    obtain ⟨γ, rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact hf γ w)

@[simp]
theorem descend_projection {Y : Type*} (f : ℍ → Y)
    (hf : ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z) (z : ℍ) :
    descend Γ f hf (projection Γ z) = f z := rfl

theorem continuous_descend {Y : Type*} [TopologicalSpace Y] (f : ℍ → Y)
    (hf : ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z) (hc : Continuous f) :
    Continuous (descend Γ f hf) :=
  (continuous_iff Γ _).mpr hc

/-- Descent is unique, so subsequent geometric constructions cannot choose a
different function on the quotient with the same values on representatives. -/
theorem descend_unique {Y : Type*} (f : ℍ → Y)
    (hf : ∀ (γ : Γ) (z : ℍ), f (γ • z) = f z) (g : OrbitSurface Γ → Y)
    (hg : ∀ z, g (projection Γ z) = f z) : g = descend Γ f hf := by
  funext x
  obtain ⟨z, rfl⟩ := projection_surjective Γ x
  exact hg z

end OrbitSurface

end WP.Geometry.HyperbolicModel
