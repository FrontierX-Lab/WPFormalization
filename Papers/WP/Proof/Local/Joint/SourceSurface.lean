import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Mathlib.Topology.Algebra.OpenSubgroup

/-! A canonical comparison of the complete source carrier with its effective
PSL quotient. The source's existing domain=univ proof is an input, not inferred
from the numerical boundary count. Only ordinary discrete/torsion-free
regularity and the previously recorded fixed quotient geometry remain external. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u
open scoped UpperHalfPlane MatrixGroups
open Set MeasureTheory Topology
namespace WP.V5.Local.Joint
open WP.V5.Local WP.V5.Local.Representation
open WP.External.HyperbolicPacking

/-- Unconstructed classical regularity of the fixed actual deck subgroup.
This does not choose a group or assume any statistical conclusion. -/
structure DeckRegularity (S : QuotientSurface.{u}) : Prop where
  discrete : DiscreteTopology (sourceDeck S)
  torsionFree : WP.V5.Local.TorsionFree (sourceDeck S)

/-- The source's actual deck subgroup as a Chabauty state. -/
@[reducible] def sourceGroup (S : QuotientSurface.{u}) (h : DeckRegularity S) : SurfaceGroup := by
  letI := h.discrete
  let C : ClosedSubgroup PSL2 :=
    { toSubgroup := sourceDeck S
      isClosed' := Subgroup.isClosed_of_discreteTopology }
  exact ⟨⟨C⟩, ⟨h.discrete, h.torsionFree⟩⟩

@[simp] theorem sourceGroup_deck (S : QuotientSurface.{u}) (h : DeckRegularity S) :
    Deck (sourceGroup S h) = sourceDeck S := rfl

theorem sourceProjection_eq_iff (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (z w : ℍ) :
    S.project z = S.project w ↔ ∃ a : Deck (sourceGroup S h), (a : PSL2) • z = w := by
  rw [S.fibers z (hc ▸ mem_univ z) w (hc ▸ mem_univ w)]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(sourceDeckEquiv S).symm a, ?_⟩
    rw [← sourceDeckEquiv_action S ((sourceDeckEquiv S).symm a) z]
    simpa using ha
  · rintro ⟨a, ha⟩
    exact ⟨sourceDeckEquiv S a, ha⟩

/-- This map is fixed on every covering representative. -/
def quotientToSource (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) : OrbitSurface (sourceGroup S h) → S.Point :=
  Quotient.lift S.project (by
    intro z w hzw
    obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.mp hzw
    apply (sourceProjection_eq_iff S hc h z w).mpr
    refine ⟨a⁻¹, ?_⟩
    change a⁻¹ • z = w
    rw [← ha]
    exact inv_smul_smul a w)

@[simp] theorem quotientToSource_projection (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (z : ℍ) :
    quotientToSource S hc h (projection (sourceGroup S h) z) = S.project z := rfl

theorem quotientToSource_bijective (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) : Function.Bijective (quotientToSource S hc h) := by
  constructor
  · intro x y hxy
    obtain ⟨z, rfl⟩ := projection_surjective (sourceGroup S h) x
    obtain ⟨w, rfl⟩ := projection_surjective (sourceGroup S h) y
    exact (projection_eq_iff (sourceGroup S h) z w).mpr
      ((sourceProjection_eq_iff S hc h z w).mp hxy)
  · intro p
    obtain ⟨z, _, rfl⟩ := S.surjective_on_domain p
    exact ⟨projection (sourceGroup S h) z, rfl⟩

def quotientSourceEquiv (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) : OrbitSurface (sourceGroup S h) ≃ S.Point :=
  Equiv.ofBijective (quotientToSource S hc h) (quotientToSource_bijective S hc h)

@[simp] theorem sourceEquiv_projection (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (z : ℍ) :
    (quotientSourceEquiv S hc h).symm (S.project z) = projection (sourceGroup S h) z := by
  apply (quotientSourceEquiv S hc h).injective
  simp only [Equiv.apply_symm_apply]
  rfl

/-- The old and new orbit-distance formulas have precisely the same terms. -/
theorem source_projection_distance (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (z w : ℍ) :
    dist (S.project z) (S.project w) =
      quotientDistance (sourceGroup S h) (projection (sourceGroup S h) z)
        (projection (sourceGroup S h) w) := by
  rw [S.quotient_distance z (hc ▸ mem_univ z) w (hc ▸ mem_univ w)]
  change sInf (range (fun a : S.Γ => dist z (a.val w))) =
    Metric.infDist z (MulAction.orbit (Deck (sourceGroup S h)) w)
  have hr : (fun q : ℍ => dist z q) '' MulAction.orbit (Deck (sourceGroup S h)) w =
      range (fun a : S.Γ => dist z (a.val w)) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hq
      exact ⟨sourceDeckEquiv S a, rfl⟩
    · rintro ⟨a, rfl⟩
      refine ⟨a.val w, ?_, rfl⟩
      apply MulAction.mem_orbit_iff.mpr
      refine ⟨(sourceDeckEquiv S).symm a, ?_⟩
      change (((sourceDeckEquiv S).symm a : sourceDeck S) : PSL2) • w = a.val w
      simpa only [MulEquiv.apply_symm_apply] using
        (sourceDeckEquiv_action S ((sourceDeckEquiv S).symm a) w).symm
  have hi := Metric.isGLB_infDist (x := z)
    (show (MulAction.orbit (Deck (sourceGroup S h)) w).Nonempty from
      ⟨w, MulAction.mem_orbit_self w⟩)
  rw [hr] at hi
  exact hi.csInf_eq (Set.range_nonempty _)

theorem quotientToSource_distance (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (x y : OrbitSurface (sourceGroup S h)) :
    dist (quotientToSource S hc h x) (quotientToSource S hc h y) =
      quotientDistance (sourceGroup S h) x y := by
  obtain ⟨z, rfl⟩ := projection_surjective (sourceGroup S h) x
  obtain ⟨w, rfl⟩ := projection_surjective (sourceGroup S h) y
  exact source_projection_distance S hc h z w

/-- No independent point-isometry choice: this is the inverse of the map
already fixed on covering representatives. The native quotient metric is the
fixed formula installed by the earlier classical geometry specification. -/
def sourceIsometry (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (hΓ : QuotientGeometrySpecification (sourceGroup S h)) :
    let := metricSpaceFromSpecification (sourceGroup S h) hΓ
    S.Point ≃ᵢ OrbitSurface (sourceGroup S h) := by
  let := metricSpaceFromSpecification (sourceGroup S h) hΓ
  refine ⟨(quotientSourceEquiv S hc h).symm, Isometry.of_dist_eq fun x y => ?_⟩
  rw [installed_dist_eq (sourceGroup S h) hΓ]
  have hd := quotientToSource_distance S hc h
    ((quotientSourceEquiv S hc h).symm x) ((quotientSourceEquiv S hc h).symm y)
  change dist ((quotientSourceEquiv S hc h) ((quotientSourceEquiv S hc h).symm x))
    ((quotientSourceEquiv S hc h) ((quotientSourceEquiv S hc h).symm y)) = _ at hd
  simp only [Equiv.apply_symm_apply] at hd
  change quotientDistance (sourceGroup S h) ((quotientSourceEquiv S hc h).symm x)
    ((quotientSourceEquiv S hc h).symm y) = dist x y
  exact hd.symm

@[simp] theorem sourceIsometry_projection (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (hΓ : QuotientGeometrySpecification (sourceGroup S h)) (z : ℍ) :
    let := metricSpaceFromSpecification (sourceGroup S h) hΓ
    sourceIsometry S hc h hΓ (S.project z) = projection (sourceGroup S h) z := by
  change (quotientSourceEquiv S hc h).symm (S.project z) = _
  exact sourceEquiv_projection S hc h z

/-- Ordinary physical area identification for these fixed maps and measures.
No proof is supplied here; matching total masses alone would not suffice. -/
def SourceAreaCompatibility (S : QuotientSurface.{u}) (hc : S.domain = univ)
    (h : DeckRegularity S) (hΓ : QuotientGeometrySpecification (sourceGroup S h)) : Prop :=
  let := metricSpaceFromSpecification (sourceGroup S h) hΓ
  MeasurePreserving (sourceIsometry S hc h hΓ) S.area (area (sourceGroup S h))

end WP.V5.Local.Joint
