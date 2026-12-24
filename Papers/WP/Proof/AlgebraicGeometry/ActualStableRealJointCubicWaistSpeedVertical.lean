import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicWaistSpeedGap

/-! The distance in the old fibre is a simple analytic collision coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Function Set
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicBoundary
open WP.Analysis.PlanarRegularity WP.Analysis.PlanarRegularity.Beltrami
open WP.V5.Local.ConformalWitness.FilledComplex

namespace Drop.Genus

variable {g n : ℕ} (hr : 2 < 2 * g + n) (i : Index (families (stable_succ hr)))
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P₀" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "W" => Model (WP.dimension g n)
local notation "R₀" => complexify (WP.dimension g (n + 1))
local notation "idx" => Projection.onIndex F i
local notation "m₀" => Projection.onChart F i
local notation "U₀" => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "A" => Pieces.curve P₀ idx
local notation "G₀" => StableMarkedFamilyOver.family (Pieces.family P₀ idx)
local notation "T" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable G₀)
local notation "o₀" y:max => LocalChart.point (FramedChart.coordinates (P₀ idx)) y
local notation "π₀" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable G₀)
local notation "mk₀" => PointedPrestableFamily.marks (StableMarkedCurveFamily.prestable G₀)
local notation "p₀" => spinPosition hr (i := i)
local notation "H₀" => System.FamilyGerm (P := domains hr) (j := idx)

variable {x : Model (WP.dimension g (n + 1))}
variable {H : Model (WP.dimension g n) × ℂ →
      Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve}
    {c : Point ((domains hr).family ((forget hr).onIndex i)).family.prestable.curve →
      Model (WP.dimension g n) × ℂ}

set_option maxHeartbeats 650000 in
-- Compare the two projections to the old curve on the actual embedded arc.
theorem spin_gap_vertical (hx : x ∈ U₀) (t : Fin n)
    (hz : (sectionAt hr t).coord i ((R₀).symm x) = 0)
    (hc : H₀ H c (m₀ x, 0)) (ht : H (m₀ x, 0) = (o₀(m₀ x)) ≫ (mk₀) t)
    (hs : Smooth (A (m₀ x)).prestable.projection) :
    ∃ v, fderiv ℂ (m₀) x v = 0 ∧ fderiv ℂ (spinGap hr i t c) x v ≠ 0 := by
  let _ := hs
  obtain ⟨a,φ,U,hU,h₀,_,_,hi,he⟩ := mark_window hr i hx (𝟙 (A (m₀ x))) t hz hs
  have ha := (he 0 (mem_of_mem_nhds hU)).1
  let j := pullback.fst (π₀) (o₀(m₀ x))
  let _ : IsClosedImmersion (o₀(m₀ x)) := isClosedImmersion_of_comp_eq_id
    ((P₀).family idx).ground _ ((P₀ idx).coordinates.ground_eq ((F).mapsChart i hx))
  have hφ : ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ U ∧ m₀ (a w) = m₀ x ∧
      (φ w).point ≫ j = (p₀) (a w) := by
    filter_upwards [hU] with w hw
    obtain ⟨hw',hb,hp⟩ := (he w hw).2.2.2
    refine ⟨hw,hb,?_⟩
    rw [← hp]
    have h := (F).atPoint_position i hw' hb (𝟙 (A (m₀ x)))
    change (overPoint hr i hw' hb (𝟙 (A (m₀ x)))).point ≫ 𝟙 _ ≫ j = _ at h
    rwa [Category.id_comp] at h
  have hb : (m₀) ∘ a =ᶠ[𝓝 0] fun _ => m₀ x := hφ.mono fun _ h => h.2.1
  have hm := (F).analytic i x hx
  have hg := (spin_gap_analytic hr i hx t hz hc ht).1
  rw [← h₀] at hm hg
  have hD := ha.differentiableAt.hasDerivAt
  have hM := (hm.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hD).deriv
  have hG := (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hD).deriv
  refine ⟨deriv a 0,?_,?_⟩
  · rw [← h₀,← hM,hb.deriv_eq,deriv_const]
  rw [← h₀,← hG]
  have hT := ha.continuousAt.tendsto
  rw [h₀] at hT
  have hp := (spin_position_plot hr i hx t hz hc ht).2.2
  apply Uniformization.deriv_ne_zero_of_injOn (hg.comp ha) (hφ.and (hT.eventually hp))
  intro u hu v hv e
  apply hi hu.1.1 hv.1.1
  apply Surface.ext
  apply (cancel_mono j).mp
  rw [hu.1.2.2,hv.1.2.2,← hu.2.1,← hv.2.1]
  apply congrArg H
  refine Prod.ext (hu.2.2.trans (hu.1.2.1.trans
    (hv.1.2.1.symm.trans hv.2.2.symm))) ?_
  change spinGap hr i t c (a u) = spinGap hr i t c (a v) at e
  rw [spinGap,spinGap,hu.1.2.1,hv.1.2.1] at e
  exact sub_left_inj.mp e

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
