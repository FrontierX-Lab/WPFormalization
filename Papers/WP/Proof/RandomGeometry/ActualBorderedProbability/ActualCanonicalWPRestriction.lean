import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualCanonicalWPCurveGeometry
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.Spectral.WeilPetersson.OrbitRestriction

/-! Restriction of ordered cuts on the canonical, positively labelled WP source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (h : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "G" => actualWeilPeterssonGeometryOfCohomologicalComparison I h
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I h
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I h
local notation "hc" => actual_wp_ambient_complete_of_cohomological_comparison I h
local notation "T₀" => actualCanonicalWPMulticurveTopology I h

set_option maxHeartbeats 1800000 in
-- Identifying both window descriptors unfolds the lifted canonical WP family twice.
/-- The coarse orbit is precisely the one obtained by restricting the actual
tuple. Both cuts use the same original cusp labels in the same lift. -/
def actualCanonicalWPRestriction : MulticurveRestrictionGeometry G H T₀ where
  restrictOrbit := (T₀).coarseOrbit
  cut_restrict := (T₀).coarseOrbit_gluing
  orbitMem_restrict := by
    intro g n r q ι p x f hp
    have hi := (T₀).orbit_injective p x f hp
    have hs := (T₀).orbit_simple p x f hp
    have hd := (T₀).orbit_disjoint p x f hp
    obtain ⟨o, ho, _⟩ := (T₀).orbit_partition x (f ∘ ι) (hi.comp ι.injective)
      (fun i => hs (ι i)) (fun i j hij => hd (ι i) (ι j) (ι.injective.ne hij))
    have st := (T₀).cut_source_stable p
    let B := (A).model g n x
    let l := chosenSourceLift B.surface
    let : DiscreteTopology l.group := source_lift_discrete B.surface l
    let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
    let β := actualCanonicalWPWindowCuspLabels I h g n st x
    let W := ∑ i, (H).length (f i)
    let σ : Window B r W := ⟨f, hi, hs, hd, fun i =>
      Finset.single_le_sum (fun j _ => ((H).length_pos (f j)).le) (Finset.mem_univ i)⟩
    let τ : Window B q W := ⟨f ∘ ι, hi.comp ι.injective, fun i => hs (ι i),
      fun i j hij => hd (ι i) (ι j) (ι.injective.ne hij), fun i => σ.property.2.2.2 (ι i)⟩
    obtain ⟨a⟩ := (actual_canonical_WP_window_descriptor_iff_orbit I h st p x σ).mpr hp
    obtain ⟨b⟩ := (actual_canonical_WP_window_descriptor_iff_orbit I h st o x τ).mpr ho
    let F : (descriptor B ((hc) g n x) l β σ).Gluing ι
        (descriptor B ((hc) g n x) l β τ) :=
      nativeOrderedCutGluing l.group (nativeTuple B ((hc) g n x) l σ)
        (nativeTuple_injective B ((hc) g n x) l σ)
        (nativeTuple_simple B ((hc) g n x) l σ) (nativeTuple_disjoint B ((hc) g n x) l σ)
        (source_lift_finite_area B.surface ((hc) g n x) l) β ι
    obtain ⟨c⟩ := ((T₀).coarseOrbit_gluing ι p).some.coarse_isomorphism
      (F.relabelFine a.symm)
    rw [(T₀).cut_classifies _ _ ⟨c.trans b⟩]
    exact ho

end WP.V5.GenuineChildCut
