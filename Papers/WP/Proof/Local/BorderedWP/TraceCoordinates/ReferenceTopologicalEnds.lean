import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Convex

/-! The three separated topological annuli in the fixed twice-punctured plane
provide a compact complement and cyclic original based groups. -/

noncomputable section
set_option autoImplicit false

open Set Function Metric WP.V5.Local.FN WP.ComplexPhaseHomotopy

namespace WP.V5.Local.BorderedWP.TraceCoordinates

private def cuspEnd (r : ℝ) (c : ℂ) : Set PantsInterior := {z | dist z.val c < r}
private def infinityEnd (r : ℝ) : Set PantsInterior := {z | r⁻¹ < ‖z.val‖}

private def puncturedBallPantsHomeomorph (r : ℝ) (hr : 0 < r) (hR : r < 1)
    (c : ℂ) (hc : c = 0 ∨ c = 1) : PuncturedComplex ≃ₜ cuspEnd r c := by
  let f := OpenPartialHomeomorph.univBall (E := ℂ) c r
  let source : ℂ ≃ₜ f.source := (Homeomorph.Set.univ ℂ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source c r).symm)
  let target : f.target ≃ₜ ball c r := Homeomorph.setCongr
    (OpenPartialHomeomorph.univBall_target c hr)
  let e := source.trans (f.toHomeomorphSourceTarget.trans target)
  have he0 : (e 0).val = c := OpenPartialHomeomorph.univBall_apply_zero c r
  have he (z : ℂ) : z ≠ 0 ↔ (e z).val ≠ c := by
    constructor
    · intro hz h
      exact hz (e.injective (Subtype.ext (h.trans he0.symm)))
    · intro hz h
      exact hz (h.symm ▸ he0)
  have hAvoid (z : ball c r) (hz : z.val ≠ c) : z.val ≠ 0 ∧ z.val ≠ 1 := by
    rcases hc with h | h
    · subst c
      refine ⟨hz, ?_⟩
      intro he
      have ht : dist z.val 0 < r := z.property
      rw [he, dist_zero_right, norm_one] at ht
      linarith [hR]
    · subst c
      refine ⟨?_, hz⟩
      intro he
      have ht : dist z.val 1 < r := z.property
      rw [he, dist_zero_left, norm_one] at ht
      linarith [hR]
  have hBack (z : cuspEnd r c) : z.val.val ≠ c := by
    rcases hc with h | h
    · exact h.symm ▸ z.val.property.1
    · exact h.symm ▸ z.val.property.2
  refine (e.subtype (q := fun z => z.val ≠ c) he).trans ?_
  exact {
    toFun := fun z => ⟨⟨z.val.val, hAvoid z.val z.property⟩, z.val.property⟩
    invFun := fun z => ⟨⟨z.val.val, z.property⟩, hBack z⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z => hAvoid z.val z.property)).subtype_mk (fun z => z.val.property)
    continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
      (fun z => z.property)).subtype_mk hBack }

private theorem pantsInv_mem (z : PantsInterior) : z.val⁻¹ ≠ 0 ∧ z.val⁻¹ ≠ 1 :=
  ⟨inv_ne_zero z.property.1, fun h => z.property.2 (inv_eq_one.mp h)⟩

private def pantsInversion : PantsInterior ≃ₜ PantsInterior where
  toFun z := ⟨z.val⁻¹, pantsInv_mem z⟩
  invFun z := ⟨z.val⁻¹, pantsInv_mem z⟩
  left_inv z := Subtype.ext (inv_inv _)
  right_inv z := Subtype.ext (inv_inv _)
  continuous_toFun := (continuous_subtype_val.inv₀ fun z : PantsInterior => z.property.1).subtype_mk pantsInv_mem
  continuous_invFun := (continuous_subtype_val.inv₀ fun z : PantsInterior => z.property.1).subtype_mk pantsInv_mem

private def infinityEndToCuspEnd (r : ℝ) (hr : 0 < r) : infinityEnd r ≃ₜ cuspEnd r 0 :=
  pantsInversion.subtype (fun z => by
    change r⁻¹ < ‖z.val‖ ↔ dist z.val⁻¹ 0 < r
    rw [dist_zero_right,norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr z.property.1) hr])

/-- The actual three annular neighborhoods at an arbitrary sufficiently small depth. -/
def referenceModelEnd (r : ℝ) : Fin 3 → Set PantsInterior :=
  ![cuspEnd r 0, cuspEnd r 1, infinityEnd r]

private def modelEndHomeomorph (r : ℝ) (hr : 0 < r) (hR : r < 1)
    (i : Fin 3) : PuncturedComplex ≃ₜ referenceModelEnd r i := by
  induction i using Fin.cases with
  | zero => exact puncturedBallPantsHomeomorph r hr hR 0 (Or.inl rfl)
  | succ i =>
    induction i using Fin.cases with
    | zero => exact puncturedBallPantsHomeomorph r hr hR 1 (Or.inr rfl)
    | succ i =>
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact (puncturedBallPantsHomeomorph r hr hR 0 (Or.inl rfl)).trans (infinityEndToCuspEnd r hr).symm

theorem referenceModelEnd_open (r : ℝ) (i : Fin 3) : IsOpen (referenceModelEnd r i) := by
  fin_cases i
  · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · exact isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
  · exact isOpen_lt continuous_const continuous_subtype_val.norm

theorem referenceModelEnd_connected (r : ℝ) (hr : 0 < r) (hR : r < 1)
    (i : Fin 3) : IsConnected (referenceModelEnd r i) := by
  let e := modelEndHomeomorph r hr hR i
  let : PathConnectedSpace PuncturedComplex :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
      (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
  let : PathConnectedSpace (referenceModelEnd r i) := e.surjective.pathConnectedSpace e.continuous
  exact isConnected_iff_connectedSpace.mpr inferInstance

private theorem two_finite_ends_disjoint {r : ℝ} (hR : r < 1/4) :
    Disjoint (cuspEnd r 0) (cuspEnd r 1) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : dist p.val 0 < r := hp
  have hq' : dist p.val 1 < r := hq
  have hD : (1 : ℝ) ≤ dist p.val 0 + dist p.val 1 := by
    simpa [dist_comm (0 : ℂ) p.val] using dist_triangle (0 : ℂ) p.val 1
  linarith

private theorem finite_end_disjoint_infinity {r : ℝ} (hr : 0 < r) (hR : r < 1/4)
    (c : ℂ) (hc : ‖c‖ ≤ 1) : Disjoint (cuspEnd r c) (infinityEnd r) := by
  rw [Set.disjoint_left]
  intro p hp hq
  have hp' : dist p.val c < r := hp
  have hq' : r⁻¹ < ‖p.val‖ := hq
  have hInv : 4 < r⁻¹ := by
    have he := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 1/4) hr).mpr hR
    norm_num at he
    exact he
  have hD := dist_triangle p.val c 0
  rw [dist_zero_right,dist_zero_right] at hD
  linarith

theorem referenceModelEnds_disjoint {r : ℝ} (hr : 0 < r) (hR : r < 1/4) :
    Pairwise (fun i j => Disjoint (referenceModelEnd r i) (referenceModelEnd r j)) := by
  intro i j h
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact two_finite_ends_disjoint hR
  · exact finite_end_disjoint_infinity hr hR 0 (by simp)
  · exact (two_finite_ends_disjoint hR).symm
  · exact (h rfl).elim
  · exact finite_end_disjoint_infinity hr hR 1 (by simp)
  · exact (finite_end_disjoint_infinity hr hR 0 (by simp)).symm
  · exact (finite_end_disjoint_infinity hr hR 1 (by simp)).symm
  · exact (h rfl).elim

theorem referenceModelEnds_compact_complement {r : ℝ} (hr : 0 < r) :
    IsCompact (⋃ i, referenceModelEnd r i)ᶜ := by
  let K : Set ℂ := closedBall (0 : ℂ) r⁻¹ ∩ {z | r ≤ dist z 0} ∩ {z | r ≤ dist z 1}
  have hK : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  have hImage : (Subtype.val : PantsInterior → ℂ) '' (⋃ i, referenceModelEnd r i)ᶜ = K := by
    ext z
    constructor
    · rintro ⟨p,hp,rfl⟩
      have h0 : ¬ dist p.val 0 < r := fun h => hp (mem_iUnion.mpr ⟨(0 : Fin 3),h⟩)
      have h1 : ¬ dist p.val 1 < r := fun h => hp (mem_iUnion.mpr ⟨(1 : Fin 3),h⟩)
      have h2 : ¬ r⁻¹ < ‖p.val‖ := fun h => hp (mem_iUnion.mpr ⟨(2 : Fin 3),h⟩)
      exact ⟨⟨mem_closedBall_zero_iff.mpr (le_of_not_gt h2),le_of_not_gt h0⟩,le_of_not_gt h1⟩
    · rintro ⟨⟨h2,h0⟩,h1⟩
      have h2 := mem_closedBall_zero_iff.mp h2
      change r ≤ dist z 0 at h0
      change r ≤ dist z 1 at h1
      have hz : z ≠ 0 ∧ z ≠ 1 := by
        constructor
        · intro he
          exact hr.not_ge (by simpa only [he,dist_self] using h0)
        · intro he
          exact hr.not_ge (by simpa only [he,dist_self] using h1)
      refine ⟨⟨z,hz⟩,?_ ,rfl⟩
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      fin_cases i
      · exact h0.not_gt hi
      · exact h1.not_gt hi
      · exact h2.not_gt hi
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rwa [hImage]

/-- The three puncture neighborhoods can be moved past any actual compact set. -/
theorem referenceModelEnds_avoid_compact {K : Set PantsInterior} (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ r < 1/4 ∧ Disjoint K (⋃ i, referenceModelEnd r i) := by
  by_cases hn : K.Nonempty
  · let f (z : PantsInterior) := min (dist z.val 0) (min (dist z.val 1) (‖z.val‖⁻¹))
    have hf : Continuous f :=
      (continuous_subtype_val.dist continuous_const).min
        ((continuous_subtype_val.dist continuous_const).min
          (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property.1)))
    have hP (z : PantsInterior) : 0 < f z :=
      lt_min (dist_pos.mpr z.property.1)
        (lt_min (dist_pos.mpr z.property.2) (inv_pos.mpr (norm_pos_iff.mpr z.property.1)))
    obtain ⟨z,hz,hmin⟩ := hK.exists_isMinOn hn hf.continuousOn
    let r := min (f z/2) (1/8)
    have hr : 0 < r := lt_min (by linarith [hP z]) (by norm_num)
    have hR : r < 1/4 := (min_le_right _ _).trans_lt (by norm_num)
    refine ⟨r,hr,hR,Set.disjoint_left.mpr ?_⟩
    intro x hx hxE
    have hV := (min_le_left (f z/2) (1/8 : ℝ)).trans
      ((half_lt_self (hP z)).le.trans (hmin hx))
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxE
    fin_cases i
    · exact ((hV.trans (min_le_left _ _))).not_gt hi
    · exact ((hV.trans ((min_le_right _ _).trans (min_le_left _ _)))).not_gt hi
    · have hi' : ‖x.val‖⁻¹ < r := (inv_lt_comm₀ (norm_pos_iff.mpr x.property.1) hr).mpr hi
      exact ((hV.trans ((min_le_right _ _).trans (min_le_right _ _)))).not_gt hi'
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact ⟨1/8,by norm_num,by norm_num,Set.empty_disjoint _⟩

/-- Each of three disjoint original proper annular neighborhoods contains a
whole distinct model end, with all three ends accounted for. -/
theorem referenceModelEnds_match_open_ends (U : Fin 3 → Set PantsInterior)
    (hU : ∀ i, IsOpen (U i)) (hDis : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hF : ∀ i, IsCompact (frontier (U i)))
    (hEscape : ∀ i (K : Set PantsInterior), IsCompact K → ∃ x ∈ U i, x ∉ K) :
    ∃ (r : ℝ) (e : Fin 3 ≃ Fin 3), 0 < r ∧ r < 1/4 ∧ ∀ i, referenceModelEnd r (e i) ⊆ U i := by
  let K := frontier (U 0) ∪ frontier (U 1) ∪ frontier (U 2)
  have hK : IsCompact K := (hF 0 |>.union (hF 1)).union (hF 2)
  obtain ⟨r,hr,hR,hAvoid⟩ := referenceModelEnds_avoid_compact hK
  have hIn (i j : Fin 3) : Disjoint (frontier (U i)) (referenceModelEnd r j) := by
    apply hAvoid.mono _ (subset_iUnion (referenceModelEnd r) j)
    fin_cases i
    · exact fun _ hh => Or.inl (Or.inl hh)
    · exact fun _ hh => Or.inl (Or.inr hh)
    · exact fun _ hh => Or.inr hh
  have hChart (i : Fin 3) : ∃ j, (referenceModelEnd r j).Nonempty ∧ referenceModelEnd r j ⊆ U i := by
    obtain ⟨x,hx,hxK⟩ := hEscape i (⋃ j, referenceModelEnd r j)ᶜ (referenceModelEnds_compact_complement hr)
    have hxE : x ∈ ⋃ j, referenceModelEnd r j := not_not.mp hxK
    obtain ⟨j,hj⟩ := mem_iUnion.mp hxE
    refine ⟨j,⟨x,hj⟩,?_⟩
    have hC := (referenceModelEnd_connected r hr (hR.trans (by norm_num)) j).isPreconnected
    have hSplit : referenceModelEnd r j ⊆ U i ∪ (closure (U i))ᶜ := by
      intro y hy
      by_cases he : y ∈ U i
      · exact Or.inl he
      · right
        intro hc
        have hFront : y ∈ frontier (U i) := by
          rw [frontier,(hU i).interior_eq]
          exact ⟨hc,he⟩
        exact (Set.disjoint_left.mp (hIn i j)) hFront hy
    have hD : Disjoint (U i) (closure (U i))ᶜ :=
      Set.disjoint_left.mpr (fun _ ha hb => hb (subset_closure ha))
    rcases hC.subset_or_subset (hU i) isClosed_closure.isOpen_compl hD hSplit with h | h
    · exact h
    · exact ((h hj) (subset_closure hx)).elim
  choose f hN hS using hChart
  have hi : Injective f := by
    intro i j h
    by_contra hne
    obtain ⟨x,hx⟩ := hN i
    exact (Set.disjoint_left.mp (hDis hne)) (hS i hx) (hS j (h ▸ hx))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  exact ⟨r,e,hr,hR,hS⟩

#print axioms referenceModelEnds_match_open_ends

end WP.V5.Local.BorderedWP.TraceCoordinates
