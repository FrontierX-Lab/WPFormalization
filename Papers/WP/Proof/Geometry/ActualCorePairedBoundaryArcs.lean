import Papers.WP.Proof.Geometry.ActualNamedRetainedPairing
import Papers.WP.Proof.Geometry.ActualTruncatedJordanFill
import Papers.WP.Proof.Geometry.ActualStandardDiskParameters
import Papers.WP.Proof.Geometry.FiniteSideMatchingRealization
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology unitInterval
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicCusps WP.Topology.CyclicArcCircle

namespace WP.Geometry.HyperbolicDirichlet.CoreMatching

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (o : ℍ) (F : Finset Γ)
    (hD : dirichletCell Γ o = finiteDirichletRegion Γ o F)
    (P : ActualIdealIndex Γ o F hD → SL(2, ℝ)) (q : ActualIdealIndex Γ o F hD → ℝ)
    (δ : ℝ) (hq : ∀ i, q i ≠ 0) (hδ : 0 < δ)

local notation "N" => Finset.card (dirichletVertices Γ o F)
local notation "τ" => actualEdgePairing Γ hf o F hD
local notation "ℓ" => actualEdgeLabel Γ hf o F hD
local notation "a" => retainedSideArc Γ o F hD P q δ hq hδ hf
local notation "S" => actualRetainedSide Γ o F hD δ

/-- The least side in each ACTUAL pair keeps its original parameter; its partner
uses the actual positive deck map and reversed original partner parameter. -/
def pairedRetainedArc (j : Fin N) (t : I) : ℍ :=
  if j ≤ τ j then a j t else ℓ j • a (τ j) (unitInterval.symm t)

theorem mate_label (j : Fin N) : ℓ (τ j) = (ℓ j)⁻¹ :=
  actualEdgePartner_label Γ hf o F hD j

theorem pairedRetainedArc_mate (j : Fin N) (t : I) :
    (ℓ j)⁻¹ • pairedRetainedArc Γ hf o F hD P q δ hq hδ j t =
      pairedRetainedArc Γ hf o F hD P q δ hq hδ (τ j) (unitInterval.symm t) := by
  have hi := actualEdgePairing_involutive Γ hf o F hD j
  have hn := actualEdgePairing_ne_self Γ hf o F hD j
  by_cases hj : j ≤ τ j
  · have hj' : ¬τ j ≤ τ (τ j) := by
      rw [hi]
      exact not_le.mpr (lt_of_le_of_ne hj (Ne.symm hn))
    rw [pairedRetainedArc, ite_eq_left hj, pairedRetainedArc, ite_eq_right hj', hi,
      unitInterval.symm_symm, mate_label]
  · have hj' : τ j ≤ τ (τ j) := by rw [hi]; exact (lt_of_not_ge hj).le
    rw [pairedRetainedArc, ite_eq_right hj, pairedRetainedArc, ite_eq_left hj', inv_smul_smul]

theorem continuous_pairedRetainedArc (j : Fin N) :
    Continuous (pairedRetainedArc Γ hf o F hD P q δ hq hδ j) := by
  unfold pairedRetainedArc
  split_ifs
  · exact continuous_retainedSideArc Γ o F hD P q δ hq hδ hf j
  · exact (continuous_const_smul (ℓ j)).comp
      ((continuous_retainedSideArc Γ o F hD P q δ hq hδ hf (τ j)).comp
        unitInterval.continuous_symm)

variable (hpole : ∀ i : ActualIdealIndex Γ o F hD, orderedDirichletVertex Γ o F hD i =
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (P i)) Complex.I)
    (hhigh : ∀ i : ActualIdealIndex Γ o F hD,
      actualIdealStripThreshold Γ hf o F hD i (P i) (hpole i) < actualHorocycleHeight (q i) δ)
    (havoid : ∀ i : ActualIdealIndex Γ o F hD,
      Disjoint (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
        (actualIdealForbidden Γ o F hD i))
    (hdisj : Pairwise (fun i k : ActualIdealIndex Γ o F hD => Disjoint
      (actualClosedCuspCap (P i) (actualHorocycleHeight (q i) δ))
      (actualClosedCuspCap (P k) (actualHorocycleHeight (q k) δ))))
    (hcut : actualTruncatedCell Γ o δ = dirichletCell Γ o \
      ⋃ i : ActualIdealIndex Γ o F hD,
        {z : ℍ | actualHorocycleHeight (q i) δ < ((P i)⁻¹ • z).im})

include hpole hhigh havoid hdisj hcut in
theorem pairedRetainedArc_mem (j : Fin N) (t : I) :
    pairedRetainedArc Γ hf o F hD P q δ hq hδ j t ∈ S j := by
  unfold pairedRetainedArc
  split_ifs
  · rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨t, rfl⟩
  · apply retainedSide_label_mem Γ hf o F hD δ j
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨unitInterval.symm t, rfl⟩

include hpole hhigh havoid hdisj hcut in
theorem pairedRetainedArc_range (j : Fin N) :
    range (pairedRetainedArc Γ hf o F hD P q δ hq hδ j) = S j := by
  apply Subset.antisymm
  · rintro x ⟨t, rfl⟩
    exact pairedRetainedArc_mem Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j t
  · intro x hx
    by_cases hj : j ≤ τ j
    · obtain ⟨t, ht⟩ := (range_retainedSideArc Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j).symm ▸ hx
      exact ⟨t, by rw [pairedRetainedArc, ite_eq_left hj, ht]⟩
    · have hy := retainedSide_inverse_label_mem Γ hf o F hD δ j x hx
      obtain ⟨t, ht⟩ := (range_retainedSideArc Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut (τ j)).symm ▸ hy
      refine ⟨unitInterval.symm t, ?_⟩
      rw [pairedRetainedArc, ite_eq_right hj, unitInterval.symm_symm, ht, smul_inv_smul]

include hpole hhigh havoid hdisj in
theorem pairedRetainedArc_injective (j : Fin N) :
    Function.Injective (pairedRetainedArc Γ hf o F hD P q δ hq hδ j) := by
  intro s t he
  by_cases hj : j ≤ τ j
  · simp only [pairedRetainedArc, ite_eq_left hj] at he
    exact injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j he
  · simp only [pairedRetainedArc, ite_eq_right hj] at he
    have hh := congrArg (fun z : ℍ => (ℓ j)⁻¹ • z) he
    simp only [inv_smul_smul] at hh
    exact unitInterval.symmHomeomorph.injective
      (injective_retainedSideArc Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj (τ j) hh)

include hpole hhigh havoid hdisj hcut in
theorem pairedRetainedArc_zero (j : Fin N) :
    pairedRetainedArc Γ hf o F hD P q δ hq hδ j 0 = a j 0 := by
  by_cases hj : j ≤ τ j
  · exact ite_eq_left hj
  · rw [pairedRetainedArc, ite_eq_right hj, unitInterval.symm_zero]
    erw [retainedSideArc_one Γ o F hD P q δ hq hδ hf (τ j),
      retainedSideArc_zero Γ o F hD P q δ hq hδ hf j]
    have he := (actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j).1
    rw [← he, smul_inv_smul]

include hpole hhigh havoid hdisj hcut in
theorem pairedRetainedArc_one (j : Fin N) :
    pairedRetainedArc Γ hf o F hD P q δ hq hδ j 1 = a j 1 := by
  by_cases hj : j ≤ τ j
  · exact ite_eq_left hj
  · rw [pairedRetainedArc, ite_eq_right hj, unitInterval.symm_one]
    erw [retainedSideArc_zero Γ o F hD P q δ hq hδ hf (τ j),
      retainedSideArc_one Γ o F hD P q δ hq hδ hf j]
    have he := (actual_retained_named_endpoints_reverse Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut j).2
    rw [← he, smul_inv_smul]

/-- Original inverse-Klein parameter as a genuine homeomorphism to its true side. -/
def originalRetainedArcHomeomorph (j : Fin N) : I ≃ₜ S j := by
  let f : I → S j := fun t => ⟨a j t, by
    rw [← range_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut]
    exact ⟨t, rfl⟩⟩
  have hfc : Continuous f := (continuous_retainedSideArc Γ o F hD P q δ hq hδ hf j).subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro t u he
      exact injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
        (congrArg (fun z : S j => z.val) he)
    · rintro ⟨z, hz⟩
      obtain ⟨t, ht⟩ := (range_retainedSideArc Γ o F hD P q δ hq hδ hf
        hpole hhigh havoid hdisj hcut j).symm ▸ hz
      exact ⟨t, Subtype.ext ht⟩
  exact (Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap

/-- The chosen representative/deck formula is another actual parameter of that SAME side. -/
def pairedRetainedArcHomeomorph (j : Fin N) : I ≃ₜ S j := by
  let f : I → S j := fun t => ⟨pairedRetainedArc Γ hf o F hD P q δ hq hδ j t,
    pairedRetainedArc_mem Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j t⟩
  have hfc : Continuous f :=
    (continuous_pairedRetainedArc Γ hf o F hD P q δ hq hδ j).subtype_mk _
  have hfb : Function.Bijective f := by
    constructor
    · intro t u he
      exact pairedRetainedArc_injective Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj j
        (congrArg (fun z : S j => z.val) he)
    · rintro ⟨z, hz⟩
      obtain ⟨t, ht⟩ := (pairedRetainedArc_range Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut j).symm ▸ hz
      exact ⟨t, Subtype.ext ht⟩
  exact (Equiv.ofBijective f hfb).toHomeomorphOfContinuousClosed hfc hfc.isClosedMap

/-- The correction is an ACTUAL homeomorphism of parameters, never an affine-deck claim. -/
def retainedArcReparam (j : Fin N) : I ≃ₜ I :=
  (pairedRetainedArcHomeomorph Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j).trans
    (originalRetainedArcHomeomorph Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut j).symm

theorem retainedArcReparam_value (j : Fin N) (t : I) :
    a j (retainedArcReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j t) =
      pairedRetainedArc Γ hf o F hD P q δ hq hδ j t := by
  let e := originalRetainedArcHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut j
  let z := pairedRetainedArcHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut j t
  exact congrArg (fun w : S j => w.val) (e.apply_symm_apply z)

theorem retainedArcReparam_zero (j : Fin N) :
    retainedArcReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j 0 = 0 := by
  apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  rw [retainedArcReparam_value, pairedRetainedArc_zero Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut]

theorem retainedArcReparam_one (j : Fin N) :
    retainedArcReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j 1 = 1 := by
  apply injective_retainedSideArc Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj j
  rw [retainedArcReparam_value, pairedRetainedArc_one Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut]

/-- This proves the cyclic direction is kept, rather than installing it as a field. -/
theorem retainedArcReparam_strictMono (j : Fin N) :
    StrictMono (retainedArcReparam Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut j) := by
  let e := retainedArcReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j
  apply e.continuous.strictMono_of_inj_boundedOrder
  · change e 0 ≤ e 1
    rw [retainedArcReparam_zero, retainedArcReparam_one]
    exact zero_le_one
  · exact e.injective

/-- Reparametrizing each marked arc by an actual endpoint-fixing interval homeomorphism
preserves the COMPLETE cyclic endpoint relation. -/
theorem cyclicFiber_reparam {α : Type*} (perm : Equiv.Perm α) (r : α → I ≃ₜ I)
    (h0 : ∀ i, r i 0 = 0) (h1 : ∀ i, r i 1 = 1) (u v : α × I)
    (h : CyclicFiber perm (u.1, r u.1 u.2) (v.1, r v.1 v.2)) : CyclicFiber perm u v := by
  rcases u with ⟨i, s⟩
  rcases v with ⟨j, t⟩
  rcases h with he | he | he
  · have hij : i = j := congrArg Prod.fst he
    subst j
    exact Or.inl (Prod.ext rfl ((r i).injective (congrArg Prod.snd he)))
  · exact Or.inr (Or.inl ⟨(r i).injective (he.1.trans (h1 i).symm),
      (r j).injective (he.2.1.trans (h0 j).symm), he.2.2⟩)
  · exact Or.inr (Or.inr ⟨(r i).injective (he.1.trans (h0 i).symm),
      (r j).injective (he.2.1.trans (h1 j).symm), he.2.2⟩)

/-- Geodesic parameters are corrected as proved above; physical horocycle parameters
are exactly their original ones. -/
def boundaryReparam : ActualBoundaryPiece Γ o F hD → I ≃ₜ I
  | .inl j => retainedArcReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j
  | .inr _ => Homeomorph.refl I

theorem boundaryReparam_zero (i : ActualBoundaryPiece Γ o F hD) :
    boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i 0 = 0 := by
  cases i with
  | inl j =>
    exact retainedArcReparam_zero Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut j
  | inr _ => rfl

theorem boundaryReparam_one (i : ActualBoundaryPiece Γ o F hD) :
    boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i 1 = 1 := by
  cases i with
  | inl j =>
    exact retainedArcReparam_one Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut j
  | inr _ => rfl

def pairedBoundaryArc (i : ActualBoundaryPiece Γ o F hD) (t : I) : ℍ :=
  actualBoundaryArc Γ o F hD P q δ hq hδ hf i
    (boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i t)

theorem pairedBoundaryArc_side (j : Fin N) (t : I) :
    pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut (.inl j) t =
      pairedRetainedArc Γ hf o F hD P q δ hq hδ j t :=
  retainedArcReparam_value Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut j t

theorem pairedBoundaryArc_horocycle (i : ActualIdealIndex Γ o F hD) (t : I) :
    pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut (.inr i) t =
      actualBoundaryArc Γ o F hD P q δ hq hδ hf (.inr i) t := rfl

theorem continuous_pairedBoundaryArc (i : ActualBoundaryPiece Γ o F hD) :
    Continuous (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i) :=
  (continuous_actualBoundaryArc Γ o F hD P q δ hq hδ hf i).comp
    (boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i).continuous

theorem pairedBoundaryArc_join (i : ActualBoundaryPiece Γ o F hD) :
    pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i 1 =
      pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
        (actualBoundaryNext Γ o F hD i) 0 := by
  simp only [pairedBoundaryArc, boundaryReparam_one, boundaryReparam_zero]
  exact actualBoundaryArc_join Γ o F hD P q δ hq hδ hf i

theorem pairedBoundaryArc_fibers (u v : ActualBoundaryPiece Γ o F hD × I)
    (he : pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut u.1 u.2 =
      pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut v.1 v.2) :
    CyclicFiber (actualBoundaryNext Γ o F hD) u v := by
  apply cyclicFiber_reparam (actualBoundaryNext Γ o F hD)
    (boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (boundaryReparam_zero Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (boundaryReparam_one Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut) u v
  exact actualBoundaryArc_fibers Γ o F hD P q δ hq hδ hf hpole hhigh havoid hdisj hcut _ _ he

theorem pairedBoundaryArc_range (i : ActualBoundaryPiece Γ o F hD) :
    range (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i) =
      range (actualBoundaryArc Γ o F hD P q δ hq hδ hf i) := by
  let e := boundaryReparam Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut i
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨e t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨e.symm t, ?_⟩
    change actualBoundaryArc Γ o F hD P q δ hq hδ hf i (e (e.symm t)) = _
    rw [e.apply_symm_apply]

/-- True retained sides are paired; genuine cut arcs are left fixed. -/
def boundaryMate : Equiv.Perm (ActualBoundaryPiece Γ o F hD) :=
  Equiv.sumCongr (actualEdgePairing Γ hf o F hD) (Equiv.refl _)

theorem boundaryMate_involutive : Function.Involutive (boundaryMate Γ hf o F hD) := by
  intro u
  cases u with
  | inl j =>
    change Sum.inl (τ (τ j)) = Sum.inl j
    rw [actualEdgePairing_involutive Γ hf o F hD j]
  | inr _ => rfl

theorem boundaryMate_fixed_iff (u : ActualBoundaryPiece Γ o F hD) :
    boundaryMate Γ hf o F hD u = u ↔ ∃ i : ActualIdealIndex Γ o F hD, u = .inr i := by
  cases u with
  | inl j =>
    constructor
    · intro he
      exact False.elim (actualEdgePairing_ne_self Γ hf o F hD j (Sum.inl.inj he))
    · rintro ⟨i, he⟩
      cases he
  | inr i =>
    constructor
    · intro _
      exact ⟨i, rfl⟩
    · intro _
      rfl

def coreBoundaryBase : ActualBoundaryPiece Γ o F hD := .inl ⟨0, by
  have hn := three_le_dirichletVertices_card Γ hf o F hD
  omega⟩

def coreBoundaryEnumeration :
    Fin (Fintype.card (ActualBoundaryPiece Γ o F hD)) ≃ ActualBoundaryPiece Γ o F hD :=
  cycleEnumeration (actualBoundaryNext Γ o F hD)
    (actualBoundaryNext_isCycleOn Γ o F hD hf) (coreBoundaryBase Γ hf o F hD)

/-- The matching is conjugated from the real side/cut involution by the REAL cyclic enumeration. -/
def coreFiniteSideMatching : WP.Topology.PartialMatchingClassification.FiniteSideMatching
    (Fintype.card (ActualBoundaryPiece Γ o F hD)) where
  mate := (coreBoundaryEnumeration Γ hf o F hD).trans
    ((boundaryMate Γ hf o F hD).trans (coreBoundaryEnumeration Γ hf o F hD).symm)
  involutive i := by
    let e := coreBoundaryEnumeration Γ hf o F hD
    change e.symm (boundaryMate Γ hf o F hD
      (e (e.symm (boundaryMate Γ hf o F hD (e i))))) = i
    rw [e.apply_symm_apply, boundaryMate_involutive, e.symm_apply_apply]

theorem coreFiniteSideMatching_fixed_iff
    (j : Fin (Fintype.card (ActualBoundaryPiece Γ o F hD))) :
    (coreFiniteSideMatching Γ hf o F hD).mate j = j ↔
      ∃ i : ActualIdealIndex Γ o F hD, coreBoundaryEnumeration Γ hf o F hD j = .inr i := by
  rw [← boundaryMate_fixed_iff Γ hf o F hD (coreBoundaryEnumeration Γ hf o F hD j)]
  let e := coreBoundaryEnumeration Γ hf o F hD
  constructor
  · intro he
    apply e.symm.injective
    exact he.trans (e.symm_apply_apply j).symm
  · intro he
    change e.symm (boundaryMate Γ hf o F hD (e j)) = j
    rw [he, e.symm_apply_apply]

include hf in
theorem coreMatching_side_count_pos :
    0 < Fintype.card (ActualBoundaryPiece Γ o F hD) := by
  have hh := actualBoundaryPiece_card_ge_three Γ o F hD hf
  omega

theorem coreMatching_mate_enumeration
    (j : Fin (Fintype.card (ActualBoundaryPiece Γ o F hD))) :
    coreBoundaryEnumeration Γ hf o F hD ((coreFiniteSideMatching Γ hf o F hD).mate j) =
      boundaryMate Γ hf o F hD (coreBoundaryEnumeration Γ hf o F hD j) :=
  (coreBoundaryEnumeration Γ hf o F hD).apply_symm_apply _

theorem coreMatching_retained_arc_reverse
    (j : Fin (Fintype.card (ActualBoundaryPiece Γ o F hD))) (k : Fin N)
    (hj : coreBoundaryEnumeration Γ hf o F hD j = .inl k) (t : I) :
    (ℓ k)⁻¹ • pairedBoundaryArc Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut (coreBoundaryEnumeration Γ hf o F hD j) t =
      pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
        (coreBoundaryEnumeration Γ hf o F hD ((coreFiniteSideMatching Γ hf o F hD).mate j))
        (unitInterval.symm t) := by
  rw [coreMatching_mate_enumeration, hj]
  change (ℓ k)⁻¹ • pairedBoundaryArc Γ hf o F hD P q δ hq hδ
      hpole hhigh havoid hdisj hcut (.inl k) t =
    pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
      (.inl (τ k)) (unitInterval.symm t)
  rw [pairedBoundaryArc_side, pairedBoundaryArc_side]
  exact pairedRetainedArc_mate Γ hf o F hD P q δ hq hδ k t

variable (γ : ActualIdealIndex Γ o F hD → Γ) (hprim : ∀ i, γ i ∈ primitiveParabolics Γ)
    (hform : ∀ i, HyperbolicMargulis.inFrame (P i) (γ i) =
      HyperbolicModel.Axial.AxisClassification.unipotent (q i) ∨
      HyperbolicMargulis.inFrame (P i) (γ i) =
        -HyperbolicModel.Axial.AxisClassification.unipotent (q i))
    (hδe : δ < 1 / 8)

include γ hprim hform hδe in
theorem pairedBoundaryArc_union_eq_frontier :
    arcUnion (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut) =
      frontier (actualTruncatedCell Γ o δ) := by
  calc
    arcUnion (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut) =
        arcUnion (actualBoundaryArc Γ o F hD P q δ hq hδ hf) := by
      unfold arcUnion
      simp_rw [pairedBoundaryArc_range Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut]
    _ = _ := actualBoundaryArc_union_eq_frontier Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hδe

/-- The prescribed circle on the ORIGINAL frontier, using all paired/free arcs and
all actual cyclic joins/fibers, with no extra boundary-partition input. -/
def pairedCoreFrontierCircle : AddCircle (1 : ℝ) ≃ₜ frontier (actualTruncatedCell Γ o δ) :=
  (circleArcHomeomorph (actualBoundaryNext Γ o F hD)
    (actualBoundaryNext_isCycleOn Γ o F hD hf) (coreBoundaryBase Γ hf o F hD)
    (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (continuous_pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (pairedBoundaryArc_join Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (pairedBoundaryArc_fibers Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)).trans
      (Homeomorph.setCongr (pairedBoundaryArc_union_eq_frontier Γ hf o F hD P q δ hq hδ
        hpole hhigh havoid hdisj hcut γ hprim hform hδe))

theorem pairedCoreFrontierCircle_segment
    (j : Fin (Fintype.card (ActualBoundaryPiece Γ o F hD))) (t : I) :
    (pairedCoreFrontierCircle Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
      γ hprim hform hδe (WP.Topology.FiniteCyclicInterval.segmentMap
        (Fintype.card (ActualBoundaryPiece Γ o F hD)) (j, t))).val =
      pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
        (coreBoundaryEnumeration Γ hf o F hD j) t :=
  circleArcHomeomorph_segment_value (actualBoundaryNext Γ o F hD)
    (actualBoundaryNext_isCycleOn Γ o F hD hf) (coreBoundaryBase Γ hf o F hD)
    (pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (continuous_pairedBoundaryArc Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (pairedBoundaryArc_join Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut)
    (pairedBoundaryArc_fibers Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut) j t

def pairedCoreSphereBoundary : sphere (0 : ℂ) 1 ≃ₜ frontier (actualTruncatedCell Γ o δ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm.trans
    (pairedCoreFrontierCircle Γ hf o F hD P q δ hq hδ hpole hhigh havoid hdisj hcut
      γ hprim hform hδe)

end WP.Geometry.HyperbolicDirichlet.CoreMatching
