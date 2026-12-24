import Papers.WP.Proof.Geometry.ActualCoreFiniteMatching
import Papers.WP.Proof.Geometry.ActualCompactConvexBoundaryPairClassification
import Papers.WP.Proof.Topology.StandardOrientableGenus
import Papers.WP.Proof.Geometry.ActualCoreBoundaryComponents
import Papers.WP.Proof.Geometry.ActualCoreAbsoluteCW

/-! Actual horocyclic cores and the same matching normalizer as genuine standard pairs. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicDirichlet.CoreMatching WP.Topology
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.PartialMatchingClassification
open WP.Topology.FiniteCyclicBoundaryPair WP.Topology.FiniteCyclicFaceOrientation
open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation NormalForm

namespace WP.Geometry.HyperbolicModel.CompleteFiniteType

/-- Number of genuine primitive parabolic cusp classes. -/
def cuspNumber (Γ : Subgroup SL(2, ℝ)) : ℕ := Nat.card (ParabolicCuspClass Γ)

/-- The physical ambient frontier, regarded as a subset of the same actual core. -/
def coreBoundary (Γ : Subgroup SL(2, ℝ)) (δ : ℝ) : Set (deepParabolicTruncation Γ δ) :=
  Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ)

theorem matching_boundary_eq {m : ℕ} (M : FiniteSideMatching m) :
    matchingFreeBoundary M = matchingFreeSideBoundary M := by
  ext x
  simp only [matchingFreeBoundary, matchingFreeSideBoundary, mem_iUnion, mem_image, mem_range,
    Set.mem_ofPred_eq]
  aesop

/-- The pair homeomorphism follows the SAME constructed normalizer, with no crosscap case. -/
theorem matching_standard_pair {m : ℕ} (M : FiniteSideMatching m) (hm : 0 < m) :
    ∃ g b : ℕ, Nonempty (StandardOrientable.PairModel (Quot M.relation)
      (matchingFreeBoundary M) g b) := by
  let F := M.presentationRealizationHomeomorph hm
  obtain ⟨N, hN, hEq⟩ := M.normalization hm
  obtain ⟨K, hK⟩ := normalizationEquivalent_pair hEq
  have hC := (normalizationEquivalent_coherent_iff hEq).mp (matching_coherent M)
  have hA (x) : x ∈ freeSideBoundary M.presentation (M.presentation_valid hm) ↔
      F x ∈ matchingFreeBoundary M := by
    rw [matching_boundary_eq]
    exact matching_freeBoundary_iff M hm x
  cases N with
  | sphere =>
      let H := F.symm.trans (K.trans canonicalSphereRealizationHomeomorph)
      have hB : matchingFreeBoundary M = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hs := (hA (F.symm x)).mpr (by simpa only [F.apply_symm_apply] using hx)
        have ht := (hK _).mp hs
        have hem := canonical_sphere_freeBoundary_empty
          (canonicalPresentation_isSurfaceValid .sphere hN)
        exact Set.notMem_empty _ (hem ▸ ht)
      exact ⟨0, 0, ⟨StandardOrientable.PairModel.ofSphere H hB⟩⟩
  | orientable g b =>
      have hv : 1 ≤ g ∨ 1 ≤ b := hN
      let H := F.symm.trans (K.trans (canonicalOrientableRealizationHomeomorph hv))
      have hB : ∀ x, x ∈ matchingFreeBoundary M ↔ H x ∈
          CanonicalOrientableBoundary.freeSideSet g b := by
        intro x
        have hs : x ∈ matchingFreeBoundary M ↔ F.symm x ∈
            freeSideBoundary M.presentation (M.presentation_valid hm) := by
          simpa only [F.apply_symm_apply] using (hA (F.symm x)).symm
        exact hs.trans ((hK _).trans
          (canonical_orientable_freeBoundary_iff g b hv (K (F.symm x))))
      exact ⟨g, b, ⟨StandardOrientable.PairModel.ofOrientable hv H hB⟩⟩
  | nonOrientable k b => exact False.elim (nonOrientable_not_coherent k b hN hC)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The relative frontier subset is literally the same ambient physical frontier. -/
def coreBoundaryHomeomorph (δ : ℝ) :
    coreBoundary Γ δ ≃ₜ frontier (deepParabolicTruncation Γ δ) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val,
    (WP.Geometry.HyperbolicCompactCore.isOpen_parabolicThinPart Γ δ).isClosed_compl
      |>.frontier_subset x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The true number of components of this actual core boundary is the actual cusp number. -/
theorem core_boundary_count (hf : OrbitSurface.area Γ univ ≠ ⊤) (δ : ℝ)
    (hδ : 0 < δ) (hsmall : δ < 1 / 4) :
    Nat.card (ConnectedComponents (coreBoundary Γ δ)) = cuspNumber Γ :=
  (Nat.card_congr (StandardOrientable.componentsEquiv (coreBoundaryHomeomorph Γ δ))).trans
    (actualCoreBoundaryComponents_card Γ hf δ hδ hsmall)

/-- All output data are built from the normal complete finite-area hypotheses. -/
structure CorePairData where
  depth : ℝ
  positive : 0 < depth
  small : depth < 1 / 8
  genus : ℕ
  pair : StandardOrientable.PairModel (deepParabolicTruncation Γ depth)
    (coreBoundary Γ depth) genus (cuspNumber Γ)
  pushIn : OrbitSurface Γ ≃ₜ interior (deepParabolicTruncation Γ depth)
  cw : CWComplex (univ : Set (deepParabolicTruncation Γ depth))
  finiteType : @RelCWComplex.Finite (deepParabolicTruncation Γ depth) _ univ ∅
    (@CWComplex.instRelCWComplex _ _ univ cw)
  dimensionTwo : ∀ k : ℕ, 3 ≤ k → IsEmpty (cw.cell k)

variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

include hf in
/-- One normal root produces the matching, same-depth pair and same-depth whole-surface push-in. -/
theorem exists_core_pair_data : Nonempty (CorePairData Γ) := by
  obtain ⟨o, ho, F, hD, _⟩ := exists_actual_compact_full_klein_region Γ hf
  obtain ⟨γ, P, q, δ, hδ, hq, hpole, _hδB, hsmall, hdata, hcut,
    hhigh, havoid, hdisj, _, _⟩ :=
      exists_actual_retained_side_arcs Γ o F hD hf ho 1 zero_lt_one
  have hprim (i) := ((mem_finiteMeetingPrimitiveLifts Γ hf o ho (γ i)).mp (hdata i).1).1
  have hform (i) := (hdata i).2
  let M := coreFiniteSideMatching Γ hf o F hD
  let hm := coreMatching_side_count_pos Γ hf o F hD
  let E := coreMatchingQuotientHomeomorph Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hsmall
  have hE : E '' matchingFreeBoundary M = Subtype.val ⁻¹'
      frontier (deepParabolicTruncation Γ δ) :=
    coreMatchingQuotientHomeomorph_freeBoundary Γ hf o F hD P q δ hq hδ
    hpole hhigh havoid hdisj hcut γ hprim hform hsmall
  obtain ⟨g, b, ⟨U⟩⟩ := matching_standard_pair M hm
  let Q : StandardOrientable.PairModel (deepParabolicTruncation Γ δ)
      (coreBoundary Γ δ) g b := {
    homeomorph := E.symm.trans U.homeomorph
    mem_boundary_iff := by
      intro x
      have hx : x ∈ coreBoundary Γ δ ↔ E.symm x ∈ matchingFreeBoundary M := by
        change x ∈ Subtype.val ⁻¹' frontier (deepParabolicTruncation Γ δ) ↔ _
        rw [← hE]
        constructor
        · rintro ⟨y, hy, he⟩
          simpa only [← he, E.symm_apply_apply] using hy
        · intro hx
          exact ⟨E.symm x, hx, E.apply_symm_apply x⟩
      exact hx.trans (U.mem_boundary_iff _) }
  have hb : b = cuspNumber Γ := Q.boundary_components_card.symm.trans
    (core_boundary_count Γ hf δ hδ (hsmall.trans (by norm_num)))
  subst b
  obtain ⟨χ, _hc, _hb, _hs, _hcover, c, hfinite, _h0, _h1, _h2, hdim, _⟩ :=
    exists_actualCoreAbsoluteCW_at_configuration Γ o F hD P q δ hq hδ hf
      hpole hhigh havoid hdisj hcut γ hprim hform hsmall
  exact ⟨⟨δ, hδ, hsmall, g, Q,
    PushIn.actualCoreInteriorHomeomorph Γ hf δ hδ (hsmall.trans (by norm_num)),
    c, hfinite, hdim⟩⟩

/-- Choice from a proved same-depth geometric pair, not from a numerical Euler expression. -/
def corePairData : CorePairData Γ := (exists_core_pair_data Γ hf).some

/-- Geometric genus from the standard polygon parameter of the constructed actual core. -/
def geometricGenus : ℕ := (corePairData Γ hf).genus

end WP.Geometry.HyperbolicModel.CompleteFiniteType
