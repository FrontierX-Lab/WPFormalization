import Papers.WP.Proof.Critical.SupercriticalCommonBoundary.PhysicalSource
import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.Mean

/-! The deterministic exclusion in Appendix Q.2, using Q.1 and Q.4 on `X`. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.EndpointCuts

open Set WP.External WP.RandomGeometry WP.V5.CommonBoundary WP.V5.EndpointWaists
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.CompetingCuts
open scoped BigOperators

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

include AC Cuts in
theorem planar_component_area {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (hg : 1 ≤ g) (f : Fin 1 → H.Primitive g n X) (hs : H.simple (f 0))
    (hphysical : PhysicalCommonBoundary A f) (S : Finset (Fin n))
    (hS : H.planarSide (f 0) = some S) :
    ∃ K : ConnectedComponents (cutComplement A f),
      ((A.model g n X).surface.area (physicalComponentRegion A f K)).toReal =
        2 * Real.pi * ((S.card : ℝ) - 1) := by
  classical
  obtain ⟨o, ho, _⟩ := T.orbit_partition X f (fun _ _ _ => Subsingleton.elim _ _)
    (fun i => Subsingleton.elim i 0 ▸ hs) (fun i j hij => (hij (Subsingleton.elim i j)).elim)
  let D := T.cut o
  have hTwo := actual_common_boundary_descriptor A T AC Cuts o X f ho hphysical
  have hcomp : (T.cut o).components = 2 := hTwo.1
  let C := Cuts.cut o X f ho
  obtain ⟨U, hU, hgU, hcusp⟩ := (T.planarSide_iff o X f ho hg 0 S).mp hS
  have hcard : U.card = 1 := by
    have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    have hpos := Finset.card_pos.mpr hU.1
    have hdiffpos := Finset.card_pos.mpr hU.2.1
    simp only [Finset.card_univ, Fintype.card_fin, hcomp] at hdiff
    omega
  obtain ⟨c, rfl⟩ := Finset.card_eq_one.mp hcard
  have hgen : (T.cut o).genus c = 0 := by
    simpa [MulticurveCutData.SideGenus,
      OneEdgeCut.singleton_internal_empty (T.cut o) (T.cut_connected o) hcomp c] using hgU
  have hcusp' : (C.piece c).model.cusps = S.card := by
    rw [← hcusp, WP.Critical.ShortConfiguration.cutComponent_cusps_eq_cuspCount C c]
    simp [MulticurveCutData.cuspSet, WP.Critical.CutGraphData.cuspCount, Fintype.card_subtype]
  have hb : (C.piece c).model.boundaries = 1 := by
    have hvertex : ∃ e : Fin 1 × Fin 2, D.edgeVertex e = c := by
      rcases OneEdgeCut.vertex_endpoints D (T.cut_connected o) c with h | h
      · exact ⟨(0, 0), h.symm⟩
      · exact ⟨(0, 1), h.symm⟩
    obtain ⟨e, he⟩ := hvertex
    let : Unique {j : Fin 1 × Fin 2 // D.edgeVertex j = c} :=
      ⟨⟨⟨e, he⟩⟩, fun j => Subtype.ext (OneEdgeCut.edgeVertex_injective D
        (T.cut_connected o) hcomp (j.property.trans he.symm))⟩
    simpa only [Fintype.card_fin, Fintype.card_unique] using Fintype.card_congr (C.halfSideEquiv c)
  refine ⟨C.componentEquiv.symm c, ?_⟩
  rw [← actual_cut_component_region A T o X f ho C c, (Cuts.region o X f ho c).area_image,
    (C.piece c).model.gauss_bonnet, ENNReal.toReal_ofReal (by positivity)]
  have heuler := (C.piece c).model.euler_eq
  rw [C.genus_eq c, hgen, hcusp', hb] at heuler
  have heq : ((C.piece c).model.negativeEuler : ℝ) + 1 = (S.card : ℝ) := by
    exact_mod_cast (show (C.piece c).model.negativeEuler + 1 = S.card by omega)
  rw [show ((C.piece c).model.negativeEuler : ℝ) = (S.card : ℝ) - 1 by linarith]

include AC Cuts in
/-- Outside both exclusion events, every common-boundary cut with the two
area bounds has a single geodesic of length strictly below the pruning scale. -/
theorem short_waist_of_common_boundary {g n r : ℕ} {X : G.Moduli g n (fun _ => 0)}
    (hg : 1 ≤ g) (hr : 0 < r) (f : Fin r → H.Primitive g n X)
    (hi : Function.Injective f)
    (hs : ∀ e, SimpleTrace (A.model g n X) (A.primitiveEquiv g n X (f e)))
    (hd : ∀ e j, e ≠ j → Disjoint
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f e)))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X (f j))))
    (hphysical : PhysicalCommonBoundary A f) {K u δ : ℝ} (hu : 0 ≤ u)
    (hδ : 2 * Real.pi * u * K < δ)
    (harea : ∀ M : ConnectedComponents (cutComplement A f),
      (∑ e, H.length (f e)) ≤ u *
        ((A.model g n X).surface.area (physicalComponentRegion A f M)).toReal)
    (hQ₁ : X ∉ physicalCommonBoundaryCompetingEvent A g n u)
    (hQ₄ : X ∉ qLongWaistEvent H g n K u) :
    r = 1 ∧ ∃ e : Fin r, ∃ S : Finset (Fin n),
      H.planarSide (f e) = some S ∧ (S.card : ℝ) ≤ K ∧ H.length (f e) < δ := by
  have hplanar : ¬ (r = 1 → ∀ e, H.planarSide (f e) = none) := fun h =>
    hQ₁ ⟨r, hr, f, hi, hs, hd, hphysical, h, harea⟩
  push Not at hplanar
  obtain ⟨rfl, e, he⟩ := hplanar
  have he0 : e = 0 := Subsingleton.elim _ _
  subst e
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.mp he
  obtain ⟨M, hM⟩ := planar_component_area A T AC Cuts hg f
    ((AC.simple_iff g n X (f 0)).mpr (hs 0)) hphysical S hS
  have hlen := harea M
  rw [hM, Fin.sum_univ_one] at hlen
  have hrad : H.length (f 0) ≤ qLongWaistRadius u S.card := by
    unfold qLongWaistRadius
    calc
      _ ≤ u * (2 * Real.pi * ((S.card : ℝ) - 1)) := hlen
      _ = _ := by ring
  have hK : (S.card : ℝ) ≤ K := by
    by_contra! hk
    exact hQ₄ ((qLongWaistCount_pos_iff H X K u).mpr ⟨f 0, S, hS, hk, hrad⟩)
  refine ⟨rfl, 0, S, hS, hK, hrad.trans_lt ?_⟩
  unfold qLongWaistRadius
  exact (mul_le_mul_of_nonneg_left (by linarith : (S.card : ℝ) - 1 ≤ K)
    (by positivity : 0 ≤ 2 * Real.pi * u)).trans_lt hδ

end WP.V5.EndpointCuts
