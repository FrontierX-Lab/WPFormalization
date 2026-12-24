import Papers.WP.Proof.Geometry.ActualUnitCuspFootBorel

/-! The actual projected mass of intersections of old ambient balls
is read by integrating the jointly Borel vertical-foot distances. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BallBorel
open WP.V5.Stage1 WP.V5.Stage1.NativeQuotient
open WP.Geometry.HyperbolicModel hiding OrbitSurface
open WP.Geometry.HyperbolicCusps

local instance projectedMassLiftDiscrete (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Γ) l

local instance projectedMassLiftFree (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  exact CoherentLift.lift_free (Deck Γ) l

private abbrev ProjectedMassOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

open WP.Geometry.HyperbolicModel.OrbitSurface in
/-- The original projected area of every measurable family of countable
intersections of old closed balls is Borel on the actual source.
The same construction reads the nearest points and retains all
contributions from the original cusp tails. -/
theorem actual_unit_projected_closedBall_intersection_mass_borel {A : Type*} [MeasurableSpace A]
    (G : A → SurfaceGroup) (hG : Measurable G) (l : ∀ a, SL2Lift (Deck (G a))) :
    ∃ (P : ∀ a, ParabolicCuspClass (l a).group → SL(2,ℝ))
      (T : ∀ a, ProjectedMassOrbitSurface (l a).group → ProjectedMassOrbitSurface (l a).group),
      (∀ a, Measurable (T a) ∧ IsClosed (range (T a)) ∧
        IsLocallyFiniteMeasure ((area (l a).group).map (T a)) ∧
        (∀ x, infDist x (range (T a)) = dist x (T a x)) ∧ IsUnitCuspProjector (l a).group (T a)) ∧
      (∀ a, Measure.map (T a) (area (l a).group) = (area (l a).group).restrict (range (T a)) +
        Measure.sum (fun c => physicalHorocycleArclength (l a).group (P a c) 1 1 (by norm_num))) ∧
      Measurable (fun q : A × ℍ × ℍ => dist
        (T q.1 (projection (l q.1).group q.2.1)) (projection (l q.1).group q.2.2)) ∧
      ∀ (I : Type*) [Countable I] (z : I → A → ℍ) (r : I → A → ℝ),
        (∀ i, Measurable (z i)) → (∀ i, Measurable (r i)) →
        Measurable (fun a => (Measure.map (T a) (area (l a).group))
          (⋂ i, closedBall (projection (l a).group (z i a)) (r i a))) := by
  obtain ⟨P,T,hT,hArea,hDist⟩ := exists_measurable_actual_unit_cusp_foot_dist G hG l
  refine ⟨P,T,hT,hArea,hDist,?_⟩
  intro I _ z r hz hr
  let d (q : A × ℍ × ℍ) : ℝ := dist
    (T q.1 (projection (l q.1).group q.2.1)) (projection (l q.1).group q.2.2)
  have hd : Measurable d := hDist
  let f (i : I) (p : A × ℍ) : A × ℍ × ℍ := (p.1,p.2,z i p.1)
  let b (i : I) (p : A × ℍ) := r i p.1
  let U (i : I) : Set (A × ℍ) := {p | (d ∘ f i) p ≤ b i p}
  let D : Set (A × ℍ) := {p | p.2 ∈ dirichletDomain (G p.1)}
  have hU (i : I) : MeasurableSet (U i) := by
    have hf : Measurable (f i) :=
      measurable_fst.prodMk (measurable_snd.prodMk ((hz i).comp measurable_fst))
    have hb : Measurable (b i) := (hr i).comp measurable_fst
    exact measurableSet_le (hd.comp hf) hb
  have hD : MeasurableSet D :=
    measurableSet_dirichletDomain_joint.preimage ((hG.comp measurable_fst).prodMk measurable_snd)
  let read (a : A) := (volume : Measure ℍ) (Prod.mk a ⁻¹' ((⋂ i, U i) ∩ D))
  have hA : Measurable read :=
    measurable_measure_prodMk_left ((MeasurableSet.iInter hU).inter hD)
  have hEq (a : A) :
      (Measure.map (T a) (area (l a).group))
        (⋂ i, closedBall (projection (l a).group (z i a)) (r i a)) = read a := by
    let p := projection (l a).group
    let V := ⋂ i, closedBall (p (z i a)) (r i a)
    have hV : MeasurableSet V := MeasurableSet.iInter fun _ => isClosed_closedBall.measurableSet
    have hp : Measurable p := measurable_projection (l a).group
    change (Measure.map (T a) (area (l a).group)) V =
      (volume : Measure ℍ) (Prod.mk a ⁻¹' ((⋂ i, U i) ∩ D))
    rw [Measure.map_apply (hT a).1 hV,
      area_eq_map_restrict (l a).group (dirichletDomain_isFundamental (G a) (l a)),
      Measure.map_apply hp (hV.preimage (hT a).1),
      Measure.restrict_apply ((hV.preimage (hT a).1).preimage hp)]
    congr 1
    ext x
    simp [D,U,V,p,d,f,b,mem_closedBall]
  exact (funext hEq).symm ▸ hA

end WP.V5.Spectral.ActualFilledNormal
