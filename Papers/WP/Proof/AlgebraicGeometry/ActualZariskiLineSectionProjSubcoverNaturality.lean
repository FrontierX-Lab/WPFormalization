import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparisonNaturality
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionRingSubcover
import Papers.WP.Proof.AlgebraicGeometry.ProjectiveGradedTransitionIso

/-! Relating the section Proj comparisons on two actual frame covers
reduces to the restrictions from their common covering refinement. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry

variable {X : Scheme.{0}} {ι κ : Type} (O : ι → X.Opens)
  (u : ∀ i j, Γ(X, O i ⊓ O j)) (r : κ → ι)

private abbrev P (i : κ) := O (r i)
private abbrev v (i j : κ) := u (r i) (r j)
private abbrev g := actualZariskiLineSectionRing_grade O u
private abbrev h := actualZariskiLineSectionRing_grade (P O r) (v O u r)
private abbrev T (d : ℕ) := actualZariskiLinePowerSections_subcover O u r d

private def φ : g O u →+*ᵍ h O u r where
  toRingHom := actualZariskiLineSectionRing_subcoverHom O u r
  map_mem := by
    rintro d x ⟨s, rfl⟩
    change actualZariskiLineSectionRing_subcoverHom O u r
      (DirectSum.of (actualZariskiLinePowerSections O u) d s) ∈ h O u r d
    rw [actualZariskiLineSectionRing_subcoverHom_of]
    exact ⟨T O u r d s, rfl⟩

private abbrev D (d : ℕ) (s : actualZariskiLinePowerSections O u d) (j : κ) :=
  actualZariskiLinePowerSections_chartOpen (P O r) (v O u r) (T O u r d s) j

private theorem hD (d : ℕ) (s : actualZariskiLinePowerSections O u d) (j : κ) :
    D O u r d s j ≤ (𝟙 X) ⁻¹ᵁ actualZariskiLinePowerSections_chartOpen O u s (r j) :=
  le_rfl

private theorem chartEval_subcover
    (d : ℕ) (s : actualZariskiLinePowerSections O u d) (j : κ) (n : ℕ)
    (x : actualZariskiLineSectionRing O u) (hx : x ∈ g O u n) :
    actualZariskiLineSectionRing_chartOpenEval (P O r) (v O u r) (T O u r d s) j (φ O u r x) =
      (𝟙 X : X ⟶ X).appLE _ _ (hD O u r d s j)
        (actualZariskiLineSectionRing_chartOpenEval O u s (r j) x) := by
  obtain ⟨b, rfl⟩ := hx
  change actualZariskiLineSectionRing_chartOpenEval (P O r) (v O u r) (T O u r d s) j
      (actualZariskiLineSectionRing_subcoverHom O u r
        (DirectSum.of (actualZariskiLinePowerSections O u) n b)) =
    (𝟙 X : X ⟶ X).appLE _ _ (hD O u r d s j)
      (actualZariskiLineSectionRing_chartOpenEval O u s (r j)
        (DirectSum.of (actualZariskiLinePowerSections O u) n b))
  rw [actualZariskiLineSectionRing_subcoverHom_of]
  unfold actualZariskiLineSectionRing_chartOpenEval
  rw [RingHom.comp_apply, actualZariskiLineSectionRing_chart_of,
    RingHom.comp_apply, actualZariskiLineSectionRing_chart_of]
  rw [actualZariskiLinePowerSections_subcover_coefficient]
  let W := D O u r d s j
  let z : Γ(X, W) := (X.presheaf.map
    (homOfLE (X.basicOpen_le (f := s.val (r j)))).op).hom (b.val (r j))
  have hi : (𝟙 X : X ⟶ X).appLE W W le_rfl = 𝟙 Γ(X, W) := by
    change (𝟙 X : X ⟶ X).app W ≫ X.presheaf.map ((𝟙 W).op) = _
    rw [Scheme.Hom.id_app, Category.id_comp, op_id]
    exact X.presheaf.map_id (op W)
  change z = (𝟙 X : X ⟶ X).appLE W W le_rfl z
  rw [hi]
  rfl

private theorem commonCover (hu : ∀ i j, IsUnit (u i j))
    (hO : actualZariskiLineSectionProj_hasPositiveCover O u) (hP : iSup (P O r) = ⊤) (x : X) :
    ∃ d : ℕ, ∃ (_ : 0 < d) (s : actualZariskiLinePowerSections O u d), ∃ j, x ∈ D O u r d s j := by
  obtain ⟨d, hd, s, i, hi⟩ := hO x
  have hx : x ∈ iSup (P O r) := by rw [hP]; exact Opens.mem_top x
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  refine ⟨d, hd, s, j, ?_⟩
  let W := (⊤ : X.Opens) ⊓ (O i ⊓ O (r j))
  have hxOld : x ∈ (⊤ : X.Opens) ⊓ O i := X.basicOpen_le (f := s.val i) hi
  have hxW : x ∈ W := ⟨hxOld.1, hxOld.2, hj⟩
  have heq := actualZariskiLinePowerSections_chartOpen_overlap O u s i (r j) (hu i (r j))
  exact (show x ∈ W ⊓ actualZariskiLinePowerSections_chartOpen O u s (r j) from
    heq ▸ ⟨hxW, hi⟩).2

/-- The selected actual covering charts still see all points where
positive sections generate. -/
theorem actualZariskiLineSectionProj_hasPositiveCover_subcover
    (hu : ∀ i j, IsUnit (u i j)) (hO : actualZariskiLineSectionProj_hasPositiveCover O u)
    (hP : iSup (P O r) = ⊤) :
    actualZariskiLineSectionProj_hasPositiveCover (P O r) (v O u r) := by
  intro x
  obtain ⟨d, hd, s, j, hx⟩ := commonCover O u r hu hO hP x
  exact ⟨d, hd, T O u r d s, j, hx⟩

private abbrev restrictRing {U V : X.Opens} (h : V ≤ U) :=
  (X.presheaf.map (homOfLE h).op).hom

variable (diag : ∀ i, restrictRing (show O i ≤ O i ⊓ O i from le_inf le_rfl le_rfl) (u i i) = 1)
  (cocycle : ∀ i j k,
    let W := O i ⊓ (O j ⊓ O k)
    restrictRing (show W ≤ O i ⊓ O j from le_inf inf_le_left (inf_le_right.trans inf_le_left))
      (u i j) * restrictRing (show W ≤ O j ⊓ O k from inf_le_right) (u j k) =
    restrictRing (show W ≤ O i ⊓ O k from le_inf inf_le_left (inf_le_right.trans inf_le_right))
      (u i k))
  (hP : iSup (P O r) = ⊤)

private abbrev e := actualZariskiLineSectionRing_subcoverIso O u r diag cocycle hP

include diag cocycle hP in
/-- A positive section on the covering subfamily extends to the actual
same positive homogeneous section on the original full frame atlas. -/
theorem actualZariskiLineSectionProj_hasPositiveCover_of_subcover
    (h : actualZariskiLineSectionProj_hasPositiveCover (P O r) (v O u r)) :
    actualZariskiLineSectionProj_hasPositiveCover O u := by
  intro x
  obtain ⟨d, hd, t, j, ht⟩ := h x
  let E := actualZariskiLinePowerSections_subcoverIso O u r diag cocycle hP d
  let s := E.symm t
  have hs : T O u r d s = t := E.apply_symm_apply t
  refine ⟨d, hd, s, r j, ?_⟩
  change x ∈ actualZariskiLinePowerSections_chartOpen (P O r) (v O u r) (T O u r d s) j
  rwa [hs]

include diag cocycle hP in
private theorem irrelevant_le :
    HomogeneousIdeal.irrelevant (h O u r) ≤
      (HomogeneousIdeal.irrelevant (g O u)).map (φ O u r) := by
  apply toIdeal_le_toIdeal_iff.mp
  rw [HomogeneousIdeal.toIdeal_map, HomogeneousIdeal.toIdeal_irrelevant_le]
  intro d hd y hy
  let x := (e O u r diag cocycle hP).symm y
  have hy₀ : e O u r diag cocycle hP x = y :=
    (e O u r diag cocycle hP).apply_symm_apply y
  have hx : x ∈ g O u d :=
    (actualZariskiLineSectionRing_subcoverIso_mem_grade O u r diag cocycle hP d x).mp
      (by rw [hy₀]; exact hy)
  have hy' := Ideal.mem_map_of_mem (φ O u r).toRingHom
    (HomogeneousIdeal.mem_irrelevant_of_mem (g O u) hd hx)
  change e O u r diag cocycle hP x ∈ _ at hy'
  rwa [hy₀] at hy'

set_option maxHeartbeats 750000 in
-- The chosen covering atlas restricts the genuine coefficients on all of its charts.
/-- The actual section Proj comparison is invariant under restriction to
a genuine covering subfamily of the original affine frames. -/
theorem actualZariskiLineSectionProj_comparison_subcover
    (hu : ∀ i j, IsUnit (u i j)) (hO : actualZariskiLineSectionProj_hasPositiveCover O u) :
    actualZariskiLineSectionProj_comparison (P O r) (v O u r)
        (fun i j => hu (r i) (r j))
        (actualZariskiLineSectionProj_hasPositiveCover_subcover O u r hu hO hP) ≫
      (projectiveIsoOfDegreeAgreement (e O u r diag cocycle hP)
        (actualZariskiLineSectionRing_subcoverIso_mem_grade O u r diag cocycle hP)).inv =
    actualZariskiLineSectionProj_comparison O u hu hO := by
  let k := φ O u r
  let hk := irrelevant_le O u r diag cocycle hP
  let m := Proj.map k hk
  let hu' := fun i j => hu (r i) (r j)
  let hO' := actualZariskiLineSectionProj_hasPositiveCover_subcover O u r hu hO hP
  change actualZariskiLineSectionProj_comparison (P O r) (v O u r) hu' hO' ≫ m =
    actualZariskiLineSectionProj_comparison O u hu hO
  apply actualZariskiLineSectionProj_hom_ext_of_pulledCover
    (P O r) (v O u r) (A := actualZariskiLinePowerSections O u)
    (fun d s => T O u r d s) (commonCover O u r hu hO hP)
  intro d hd s j
  let t := T O u r d s
  have hNat := actualZariskiLineSectionProj_chartMap_natural O u (P O r) (v O u r)
    (𝟙 X) k hk hd s t (actualZariskiLineSectionRing_subcoverHom_of O u r d s)
    (r j) j (hD O u r d s j) (chartEval_subcover O u r d s j)
  rw [← Category.assoc, actualZariskiLineSectionProj_comparison_chart (P O r) (v O u r)
      hu' hO' t j hd, hNat,
    ← actualZariskiLineSectionProj_comparison_chart O u hu hO s (r j) hd,
    ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.comp_id]

end WP.AlgebraicGeometry
