import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.PhysicalSource

/-! Appendix L's common-boundary characterization on one original surface.
Deleting one slot restores that physical curve and joins exactly its two
incident vertices through the proved ordinary cut-restriction dictionary. -/

noncomputable section
set_option autoImplicit false

open Set
universe u v w z

namespace WP.V5.CommonBoundary

open WP WP.External WP.V5.CompetingCuts
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicRegionGeometry

private theorem two_vertices_cover {m : ℕ} (hm : m = 2) {a b : Fin m} (hne : a ≠ b)
    (c : Fin m) : c = a ∨ c = b := by
  subst m
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

private theorem two_side_gluing_components_one {n r q : ℕ} {D : MulticurveCutData n r}
    (hD : TwoSide D) {ι : Fin q ↪ Fin r} (hι : ¬ Function.Surjective ι)
    {E : MulticurveCutData n q} (G : D.Gluing ι E) : E.components = 1 := by
  classical
  change ¬ ∀ e, ∃ j, ι j = e at hι
  push Not at hι
  obtain ⟨e,he⟩ := hι
  let a := D.edgeVertex (e,0)
  let b := D.edgeVertex (e,1)
  have hab : G.vertexMap a = G.vertexMap b := G.deleted_same_vertex e (by rintro ⟨j,hj⟩; exact he j hj)
  have hAll (v : Fin D.components) : G.vertexMap v = G.vertexMap a := by
    rcases two_vertices_cover hD.1 (hD.2 e) v with ha | hb
    · exact congrArg G.vertexMap ha
    · exact (congrArg G.vertexMap hb).trans hab.symm
  let f : Fin 1 → Fin E.components := fun _ => G.vertexMap a
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨v,rfl⟩ := G.vertex_surjective y
    exact ⟨0,(hAll v).symm⟩
  have hle := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fin] at hle
  have hpos := (G.vertexMap a).isLt
  omega

private theorem reachable_after_one_restore {n r : ℕ} (D : MulticurveCutData n (r+1))
    (e : Fin (r+1)) {v : Fin D.components}
    (h : Relation.ReflTransGen (D.DeletedAdjacent e.succAboveEmb) (D.edgeVertex (e,0)) v) :
    v = D.edgeVertex (e,0) ∨ v = D.edgeVertex (e,1) := by
  induction h with
  | refl => exact Or.inl rfl
  | @tail a b _ hstep _ =>
      obtain ⟨e',he',hslots⟩ := hstep
      have he : e' = e := by
        by_contra hne
        exact he' (Fin.exists_succAbove_eq hne)
      subst e'
      exact hslots.elim (fun h => Or.inr h.2.symm) (fun h => Or.inl h.2.symm)

private theorem all_vertices_after_one_restore {n r : ℕ} {D : MulticurveCutData n (r+1)}
    {e : Fin (r+1)} {E : MulticurveCutData n r} (G : D.Gluing e.succAboveEmb E)
    (hE : E.components = 1) (v : Fin D.components) :
    v = D.edgeVertex (e,0) ∨ v = D.edgeVertex (e,1) := by
  apply reachable_after_one_restore D e
  apply G.fiber_connected
  apply Fin.ext
  have h := (G.vertexMap (D.edgeVertex (e,0))).isLt
  have h' := (G.vertexMap v).isLt
  omega

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
theorem cut_complement_component_card_eq_orbit {g n r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X)
    (ho : T.orbitMem o X f) :
    Nat.card (ConnectedComponents (cutComplement A f)) = (T.cut o).components :=
  (Nat.card_congr (Cuts.cut o X f ho).componentEquiv).trans (Nat.card_fin _)

include AC Cuts in
/-- Every physical waist of a loop-free two-vertex cut meets the frontier
    of each of the two actual complementary regions. -/
theorem physical_common_boundary_of_descriptor {g n r : ℕ} (o : T.Orbit g n r)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X)
    (ho : T.orbitMem o X f) (hTwo : TwoSide (T.cut o)) :
    PhysicalCommonBoundary A f := by
  let C := Cuts.cut o X f ho
  refine ⟨(cut_complement_component_card_eq_orbit A T AC Cuts o X f ho).trans hTwo.1,?_⟩
  intro e K
  let v := C.componentEquiv K
  have hSide (s : Fin 2) (hs : (T.cut o).edgeVertex (e,s) = v) :
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)) ⊆
        frontier (physicalComponentRegion A f K) := by
    have hv : C.componentEquiv.symm v = K := C.componentEquiv.symm_apply_apply K
    rw [←hv,←actual_cut_component_region A T o X f ho C v,(Cuts.region o X f ho v).frontier_image]
    let s₀ : {t : Fin r × Fin 2 // (T.cut o).edgeVertex t = v} := ⟨(e,s),hs⟩
    let j := (C.halfSideEquiv v).symm s₀
    have hJ := C.boundary_eq v j
    rw [show C.halfSideEquiv v j = s₀ from (C.halfSideEquiv v).apply_symm_apply s₀] at hJ
    rw [←hJ]
    change (A.model g n X).curves.trace
      ((C.piece v).primitiveProjection ((C.piece v).boundary.curve j)) ⊆
      ⋃ j, (A.model g n X).curves.trace
        ((C.piece v).primitiveProjection ((C.piece v).boundary.curve j))
    exact subset_iUnion (fun j => (A.model g n X).curves.trace
      ((C.piece v).primitiveProjection ((C.piece v).boundary.curve j))) j
  rcases two_vertices_cover hTwo.1 (hTwo.2 e) v with h | h
  · exact hSide 0 h.symm
  · exact hSide 1 h.symm

/-- On an actual finite nonempty cut, the original complement is separated
    and the complement of every strictly smaller subfamily is connected. -/
def PhysicalInclusionMinimalSeparating {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (f : Fin (r+1) → H.Primitive g n X) : Prop :=
  1 < Nat.card (ConnectedComponents (cutComplement A f)) ∧
  ∀ (q : ℕ) (ι : Fin q ↪ Fin (r+1)), ¬ Function.Surjective ι →
    Nat.card (ConnectedComponents (cutComplement A (fun j => f (ι j)))) = 1

include AC Cuts in
/-- Appendix L's equivalence, for the original complement and all its
    original proper cut subfamilies. -/
theorem physical_common_boundary_iff_minimal_separating {g n r : ℕ}
    (RG : MulticurveRestrictionGeometry G H T) (o : T.Orbit g n (r+1))
    (X : G.Moduli g n (fun _ => 0)) (f : Fin (r+1) → H.Primitive g n X)
    (ho : T.orbitMem o X f) :
    PhysicalCommonBoundary A f ↔ PhysicalInclusionMinimalSeparating A f := by
  classical
  let D := T.cut o
  have hcomp := cut_complement_component_card_eq_orbit A T AC Cuts o X f ho
  have hRestrict (q : ℕ) (ι : Fin q ↪ Fin (r+1)) :
      Nat.card (ConnectedComponents (cutComplement A (fun j => f (ι j)))) =
        (T.cut (RG.restrictOrbit ι o)).components :=
    cut_complement_component_card_eq_orbit A T AC Cuts (RG.restrictOrbit ι o) X _
      (RG.orbitMem_restrict ι o X f ho)
  constructor
  · intro h
    have hTwo := actual_common_boundary_descriptor A T AC Cuts o X f ho h
    refine ⟨by rw [hcomp,hTwo.1]; decide,?_⟩
    intro q ι hι
    obtain ⟨glue⟩ := RG.cut_restrict ι o
    exact (hRestrict q ι).trans (two_side_gluing_components_one hTwo hι glue)
  · rintro ⟨hsep,hmin⟩
    rw [hcomp] at hsep
    change 1 < D.components at hsep
    have hEvery (e : Fin (r+1)) (v : Fin D.components) :
        v = D.edgeVertex (e,0) ∨ v = D.edgeVertex (e,1) := by
      have hι : ¬ Function.Surjective e.succAboveEmb := by
        intro he
        obtain ⟨j,hj⟩ := he e
        exact Fin.succAbove_ne e j hj
      obtain ⟨glue⟩ := RG.cut_restrict e.succAboveEmb o
      have hOne := (hRestrict r e.succAboveEmb).symm.trans (hmin r e.succAboveEmb hι)
      exact all_vertices_after_one_restore glue hOne v
    let a := D.edgeVertex (0,0)
    let b := D.edgeVertex (0,1)
    let out : Fin 2 → Fin D.components := fun j => if j = 0 then a else b
    have hOut : Function.Surjective out := by
      intro v
      rcases hEvery 0 v with hv | hv
      · exact ⟨0,by simpa [out] using hv.symm⟩
      · exact ⟨1,by simpa [out] using hv.symm⟩
    have hle : D.components ≤ 2 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective out hOut
    apply physical_common_boundary_of_descriptor A T AC Cuts o X f ho
    refine ⟨by change D.components = 2; omega,?_⟩
    intro e hloop
    let single : Fin 1 → Fin D.components := fun _ => D.edgeVertex (e,0)
    have hs : Function.Surjective single := by
      intro v
      rcases hEvery e v with hv | hv
      · exact ⟨0,hv.symm⟩
      · exact ⟨0,hloop.trans hv.symm⟩
    have hOne : D.components ≤ 1 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective single hs
    omega

private theorem two_side_genus_zero_of_planar_label {n r : ℕ} {D : MulticurveCutData n r}
    (hTwo : TwoSide D) {e : Fin r} {S : Finset (Fin n)} (hS : D.PlanarSide e S) :
    ∃ v : Fin D.components, D.genus v = 0 := by
  obtain ⟨U,hSide,hGenus,_⟩ := hS
  obtain ⟨a,ha⟩ := hSide.1
  obtain ⟨b,hb⟩ := hSide.2.1
  have hb' : b ∉ U := (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := fun h => hb' (h ▸ ha)
  have hU : U = {a} := by
    ext v
    rw [Finset.mem_singleton]
    constructor
    · intro hv
      rcases two_vertices_cover hTwo.1 hab v with h | h
      · exact h
      · exact (hb' (h ▸ hv)).elim
    · rintro rfl
      exact ha
  have hNoInternal : D.internalEdges {a} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    simp only [MulticurveCutData.internalEdges,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_singleton] at hi
    exact (hTwo.2 i) (hi.1.trans hi.2.symm)
  refine ⟨a,?_⟩
  simp [MulticurveCutData.SideGenus,hU,hNoInternal] at hGenus
  exact hGenus

open MeasureTheory

include AC Cuts in
/-- The original measurable orbit event implies the literal geometric
    competing event. Its area comparison is transported between
    realizations of the same original numbered cut by Gauss--Bonnet. -/
theorem actual_competing_event_subset_physical {g n : ℕ} (hg : 1 ≤ g) {u : ℝ} (hu : 0 ≤ u) :
    actualTwoSideCompetingEvent A T g n u ⊆ physicalCommonBoundaryCompetingEvent A g n u := by
  rintro X ⟨r,hr,o,hNot,f,hf,C,hRatio⟩
  let D := T.cut o.val
  let R := orderedOrbitRealization T hr o
  let C₀ := Cuts.cut o.val X f hf
  have hInj := T.orbit_injective o.val X f hf
  have hRatio' :
      (∑ e,H.length (f e)) /
        min (((C₀.piece (R.vertices.symm 0)).model.surface.area univ).toReal)
          (((C₀.piece (R.vertices.symm 1)).model.surface.area univ).toReal) ≤ u := by
    change (∑ e,H.length (f e)) /
      min (((C.piece (R.vertices.symm 0)).model.surface.area univ).toReal)
        (((C.piece (R.vertices.symm 1)).model.surface.area univ).toReal) ≤ u at hRatio
    rw [original_side_area T hr o C 0, original_side_area T hr o C 1] at hRatio
    rw [original_side_area T hr o C₀ 0, original_side_area T hr o C₀ 1]
    exact hRatio
  refine ⟨r,hr,f,hInj,(fun i => (AC.simple_iff g n X (f i)).mp (T.orbit_simple o.val X f hf i)),
    (fun i j h => (AC.disjoint_iff g n X (f i) (f j) (hInj.ne h)).mp
      (T.orbit_disjoint o.val X f hf i j h)),
    physical_common_boundary_of_descriptor A T AC Cuts o.val X f hf o.property,?_,?_⟩
  · intro hr₁ i
    cases hs : H.planarSide (f i) with
    | none => rfl
    | some S =>
        exfalso
        obtain ⟨v,hv⟩ := two_side_genus_zero_of_planar_label o.property
          ((T.planarSide_iff o.val X f hf hg i S).mp hs)
        apply hNot
        refine ⟨hr₁,?_⟩
        change R.genus 0 = 0
        have hv₀ : R.genus (R.vertices v) = 0 := by
          change D.genus (R.vertices.symm (R.vertices v)) = 0
          rw [R.vertices.symm_apply_apply,hv]
        rcases two_vertices_cover rfl (show (0:Fin 2) ≠ 1 by decide) (R.vertices v) with h | h
        · rwa [h] at hv₀
        · rw [h] at hv₀
          exact Nat.eq_zero_of_le_zero
            ((orderedTwoSide_genus_le D hr o.property).trans_eq hv₀)
  · intro K
    have ha (i : Fin 2) : 0 < ((C₀.piece (R.vertices.symm i)).model.surface.area univ).toReal := by
      rw [original_side_area T hr o C₀ i]
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos)
        (by exact_mod_cast orbit_side_complexity_pos T hr o i)
    have hn := (div_le_iff₀ (lt_min (ha 0) (ha 1))).mp hRatio'
    rw [mul_min_of_nonneg _ _ hu] at hn
    have hAllow (j : Fin 2) : (∑ e,H.length (f e)) ≤
        u * ((C₀.piece (R.vertices.symm j)).model.surface.area univ).toReal := by
      fin_cases j
      · exact (le_min_iff.mp hn).1
      · exact (le_min_iff.mp hn).2
    let v := C₀.componentEquiv K
    have hArea : (A.model g n X).surface.area (physicalComponentRegion A f K) =
        (C₀.piece v).model.surface.area univ := by
      rw [←show C₀.componentEquiv.symm v = K from C₀.componentEquiv.symm_apply_apply K,
        ←actual_cut_component_region A T o.val X f hf C₀ v]
      exact (Cuts.region o.val X f hf v).area_image
    rw [hArea]
    exact R.vertices.symm_apply_apply v ▸ hAllow (R.vertices v)

include AC Cuts in
/-- The physical and measurable orbit descriptions are equal on the
    original WP sample, with precisely the same competing cuts. -/
theorem physical_competing_event_eq_original {g n : ℕ} (hg : 1 ≤ g) {u : ℝ} (hu : 0 ≤ u) :
    physicalCommonBoundaryCompetingEvent A g n u = actualTwoSideCompetingEvent A T g n u :=
  Set.Subset.antisymm (physical_common_boundary_event_subset A T AC Cuts hg hu)
    (actual_competing_event_subset_physical A T AC Cuts hg hu)

include AC Cuts in
theorem measurable_physical_competing_event (MI : MirzakhaniIntegration G H T)
    {g n : ℕ} (hg : 1 ≤ g) {u : ℝ} (hu : 0 ≤ u) :
    MeasurableSet (physicalCommonBoundaryCompetingEvent A g n u) := by
  rw [physical_competing_event_eq_original A T AC Cuts hg hu]
  exact actual_common_boundary_event_measurable T A AC Cuts MI g n u

include AC Cuts in
/-- Lemma L.1 for the measurable literal common-boundary event,
    throughout the original uniform range. -/
theorem original_l1_physical_common_boundary_probability_bound
    (MI : MirzakhaniIntegration G H T) (RG : MulticurveRestrictionGeometry G H T)
    (M : ℝ) (hM : 0 < M) :
    ∃ u₀ C : ℝ, 0 < u₀ ∧ 0 < C ∧ ∃ g₀ n₀ : ℕ, 3 ≤ g₀ ∧ 2 ≤ n₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → n₀ ≤ n → (n : ℝ) ≤ M * (g : ℝ) →
      ∀ u ∈ Ioc (0 : ℝ) u₀,
        MeasurableSet (physicalCommonBoundaryCompetingEvent A g n u) ∧
        wpProbability G g n (physicalCommonBoundaryCompetingEvent A g n u) ≤
          ENNReal.ofReal (C * (u ^ 4 + u ^ 2 / (g : ℝ))) := by
  obtain ⟨u₀,C,hu₀,hC,g₀,n₀,hg₀,hn₀,h⟩ :=
    original_physical_common_boundary_probability_bound A T AC Cuts MI RG M hM
  refine ⟨u₀,C,hu₀,hC,g₀,n₀,hg₀,hn₀,?_⟩
  intro g n hg hn hng u hu
  rw [physical_competing_event_eq_original A T AC Cuts (by omega) hu.1.le]
  exact ⟨(h g n hg hn hng u hu).1, (h g n hg hn hng u hu).2.2⟩

end WP.V5.CommonBoundary
