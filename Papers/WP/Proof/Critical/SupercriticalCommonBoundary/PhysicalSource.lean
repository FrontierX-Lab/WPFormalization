import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.Recognition
import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.Probability
import Papers.WP.Proof.RandomGeometry.PrimitiveOneEdgeClassification

/-! The physical common-boundary family is defined without an orbit or cut
graph. The original full orbit partition and actual component/frontier
dictionary record it in the SAME L.1 WP event. No loop-decorated two-component
family is included. A measurable cover suffices; the physical existential
set itself is not asserted Borel without an independent recognition converse. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal Topology
namespace WP.V5.CommonBoundary
open WP WP.External WP.Critical WP.RandomGeometry WP.V5.CompetingCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortActualCutRealizationGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

def physicalCommonBoundaryCompetingEvent (g n : ℕ) (u : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ r : ℕ, 0 < r ∧ ∃ f : Fin r → H.Primitive g n X,
    Function.Injective f ∧
    (∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e))) ∧
    (∀ e j, e ≠ j → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f j)))) ∧
    PhysicalCommonBoundary A f ∧
    (r = 1 → ∀ e, H.planarSide (f e) = none) ∧
    ∀ K : ConnectedComponents (cutComplement A f),
      (∑ e, H.length (f e)) ≤ u *
        ((A.model g n X).surface.area (physicalComponentRegion A f K)).toReal}

include AC Cuts in
theorem physical_common_boundary_event_subset {g n : ℕ} (hg : 1 ≤ g)
    {u : ℝ} (hu : 0 ≤ u) :
    physicalCommonBoundaryCompetingEvent A g n u ⊆
      actualTwoSideCompetingEvent A T g n u := by
  rintro X ⟨r, hr, f, hi, hs, hd, hcommon, hnotplanar, hlen⟩
  have hsH (e : Fin r) : H.simple (f e) := (AC.simple_iff g n X (f e)).mpr (hs e)
  have hdT (e j : Fin r) (hne : e ≠ j) : T.disjoint (f e) (f j) :=
    (AC.disjoint_iff g n X (f e) (f j) (hi.ne hne)).mpr (hd e j hne)
  obtain ⟨o, ho, _huniq⟩ := T.orbit_partition X f hi hsH hdT
  have hTwo := actual_common_boundary_descriptor A T AC Cuts o X f ho hcommon
  let ot : TwoSideOrbit T g n r := ⟨o, hTwo⟩
  have hnot : ¬(r = 1 ∧ (twoSideAllocation T hr ot).1.val = 0) := by
    rintro ⟨hr1, hgen0⟩
    subst r
    have hcases := primitive_one_edge_nonplanar_cases T hg o X f ho (hnotplanar rfl 0)
    have hgen : ∀ c, 1 ≤ (T.cut o).genus c := by
      rcases hcases with hcomp | hcomp
      · have hc : (T.cut o).components = 2 := hTwo.1
        omega
      · exact hcomp.2
    have hpos := hgen ((orderedOrbitRealization T hr ot).vertices.symm 0)
    change 1 ≤ (twoSideAllocation T hr ot).1.val at hpos
    omega
  let C := Cuts.cut o X f ho
  have harea (c : Fin (T.cut o).components) :
      (A.model g n X).surface.area (physicalComponentRegion A f (C.componentEquiv.symm c)) =
        (C.piece c).model.surface.area univ := by
    rw [←actual_cut_component_region A T o X f ho C c]
    exact (Cuts.region o X f ho c).area_image
  have hlen0 := hlen (C.componentEquiv.symm ((orderedOrbitRealization T hr ot).vertices.symm 0))
  have hlen1 := hlen (C.componentEquiv.symm ((orderedOrbitRealization T hr ot).vertices.symm 1))
  rw [harea] at hlen0 hlen1
  have hden0 : 0 < ((C.piece ((orderedOrbitRealization T hr ot).vertices.symm 0)).model.surface.area univ).toReal := by
    rw [original_side_area T hr ot C 0]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (by exact_mod_cast orbit_side_complexity_pos T hr ot 0)
  have hden1 : 0 < ((C.piece ((orderedOrbitRealization T hr ot).vertices.symm 1)).model.surface.area univ).toReal := by
    rw [original_side_area T hr ot C 1]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
      (by exact_mod_cast orbit_side_complexity_pos T hr ot 1)
  refine ⟨r, hr, ot, hnot, f, ho, C, ?_⟩
  apply (div_le_iff₀ (lt_min hden0 hden1)).mpr
  rw [mul_min_of_nonneg _ _ hu]
  exact le_min hlen0 hlen1

include AC Cuts in
theorem original_physical_common_boundary_probability_bound
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (M : ℝ) (hM : 0 < M) :
    ∃ u0 C : ℝ, 0 < u0 ∧ 0 < C ∧ ∃ g0 n0 : ℕ, 3 ≤ g0 ∧ 2 ≤ n0 ∧
      ∀ g n : ℕ, g0 ≤ g → n0 ≤ n → (n : ℝ) ≤ M * (g : ℝ) →
      ∀ u ∈ Ioc (0 : ℝ) u0,
        MeasurableSet (actualTwoSideCompetingEvent A T g n u) ∧
        physicalCommonBoundaryCompetingEvent A g n u ⊆ actualTwoSideCompetingEvent A T g n u ∧
        wpProbability G g n (actualTwoSideCompetingEvent A T g n u) ≤
          ENNReal.ofReal (C * (u ^ 4 + u ^ 2 / (g : ℝ))) := by
  obtain ⟨u0, C, hu0, hC, g0, n0, hg0, hn0, hbound⟩ :=
    original_actual_twoSide_competing_cuts A T MI RG M hM
  refine ⟨u0, C, hu0, hC, g0, n0, hg0, hn0, ?_⟩
  intro g n hgg hnn hng u hu
  exact ⟨actual_common_boundary_event_measurable T A AC Cuts MI g n u,
    physical_common_boundary_event_subset A T AC Cuts (by omega) hu.1.le,
    hbound g n hgg hnn hng u hu⟩

include AC Cuts in
theorem original_physical_common_boundary_measurable_exclusion
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (M : ℝ) (hM : 0 < M) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (hng : ∀ᶠ m in atTop, (ns m : ℝ) ≤ M * (gs m : ℝ))
    (u : ℕ → ℝ) (hu : ∀ᶠ m in atTop, 0 < u m)
    (hulim : Tendsto u atTop (𝓝 0)) :
    ∃ E : (m : ℕ) → Set (G.Moduli (gs m) (ns m) (fun _ => 0)),
      (∀ m, MeasurableSet (E m)) ∧
      Tendsto (fun m => wpProbability G (gs m) (ns m) (E m)) atTop (𝓝 0) ∧
      ∀ᶠ m in atTop, ∀ X : G.Moduli (gs m) (ns m) (fun _ => 0),
        X ∉ E m → X ∉ physicalCommonBoundaryCompetingEvent A (gs m) (ns m) (u m) := by
  obtain ⟨hmeas, hprob⟩ := original_common_boundary_probability_tendsto_zero A T AC Cuts
    MI RG M hM gs ns hg hn hng u hu hulim
  refine ⟨fun m => actualTwoSideCompetingEvent A T (gs m) (ns m) (u m), hmeas, hprob, ?_⟩
  filter_upwards [hg.eventually_ge_atTop 1, hu] with m hgm hum
  intro X hX hphysical
  exact hX (physical_common_boundary_event_subset A T AC Cuts hgm hum.le hphysical)

end WP.V5.CommonBoundary
