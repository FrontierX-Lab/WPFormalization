import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalCensus

/-! Disintegrate the actual deck word series over mapping-class stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

open MulAction

abbrev physicalOrbits (U : Set S.Words) := orbit S.G '' U

def seedWord {U : Set S.Words} (v : physicalOrbits U) : S.Words := v.property.choose

theorem seedWord_mem {U : Set S.Words} (v : physicalOrbits U) : seedWord v ∈ U :=
  v.property.choose_spec.1

theorem seedWord_orbit {U : Set S.Words} (v : physicalOrbits U) :
    orbit S.G (seedWord v) = v.val :=
  v.property.choose_spec.2

theorem physicalOrbits_countable (U : Set S.Words) : Countable (physicalOrbits U) := by
  let _ := countable_words S
  exact ((Set.to_countable U).image _).to_subtype

def joiningOrbits (U : Set S.Words) (hU : ∀ {w}, w ∈ U → orbit S.G w ⊆ U) :
    (Σ v : physicalOrbits U, orbit S.G (seedWord v)) ≃ U :=
  Equiv.ofBijective (fun t => ⟨t.2.val,hU (seedWord_mem t.1) t.2.property⟩) (by
    constructor
    · rintro ⟨v,w⟩ ⟨b,c⟩ h
      have he : w.val = c.val := congrArg Subtype.val h
      have hv : v = b := by
        apply Subtype.ext
        rw [← seedWord_orbit v,← seedWord_orbit b,← orbit_eq_iff.mpr w.property,
          ← orbit_eq_iff.mpr c.property,he]
      subst b
      exact congrArg (Sigma.mk v) (Subtype.ext he)
    intro w
    let v : physicalOrbits U := ⟨orbit S.G w.val,w.val,w.property,rfl⟩
    have hw : w.val ∈ orbit S.G (seedWord v) := orbit_eq_iff.mp (seedWord_orbit v).symm
    exact ⟨⟨v,w.val,hw⟩,rfl⟩)

def wordSeries (w : S.Words) (f : ℝ × ℝ → ℝ≥0∞) (x : S.X) :=
  ∑' c : S.G ⧸ stabilizer S.G w, f (readWords (c.out⁻¹ • x) w)

theorem partition_words (U : Set S.Words) (hU : ∀ {w}, w ∈ U → orbit S.G w ⊆ U)
    (f : ℝ × ℝ → ℝ≥0∞) (x : S.X) :
    physicalWordSum U f x = ∑' v : physicalOrbits U, wordSeries (seedWord v) f x := by
  rw [physicalWordSum,← (joiningOrbits U hU).tsum_eq,ENNReal.tsum_sigma']
  apply tsum_congr
  intro v
  let w := seedWord v
  change (∑' u : orbit S.G w, f (readWords x u.val)) = _
  rw [← (orbitEquivQuotientStabilizer S.G w).symm.tsum_eq]
  apply tsum_congr
  intro c
  rw [readWords_move,← orbitEquivQuotientStabilizer_symm_apply,QuotientGroup.out_eq']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
