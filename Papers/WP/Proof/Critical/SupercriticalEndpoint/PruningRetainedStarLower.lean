import Papers.WP.Proof.Spectral.Supercritical.RetainedGraphTrial.SourceLower
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Source
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedCentralComponent

/-! Copy the Q.6 star onto entire high-edge components, and use the
existing physical collar trial and min–max for the lower half of Q.14. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.PruningRetainedStarLower

open Set WP.External WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.NativeRetainedStar WP.V5.Stage1.PruningRetainedGoodEvent
open scoped BigOperators

section Graph

variable {n k : ℕ} (D : MulticurveCutData n k)
  (U : Fin k → Finset (Fin D.components)) (E : Finset (Fin k))

open Classical in
/-- Its unique retained side labels each original vertex, with the
vertices outside every retained side assigned to the root. -/
def componentIndex (v : Fin D.components) : Option (Fin E.card) :=
  if h : ∃ j : Fin E.card, v ∈ U (selectedEdge E j) then some h.choose else none

/-- Copy the same complex value onto every original vertex of a
contracted high-edge component. -/
def componentCopy : (Option (Fin E.card) → ℂ) →ₗ[ℂ] (Fin D.components → ℂ) where
  toFun a v := a (componentIndex D U E v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem componentIndex_center (v : Fin D.components)
    (hv : ∀ e ∈ E, v ∉ U e) : componentIndex D U E v = none := by
  have h : ¬ ∃ j : Fin E.card, v ∈ U (selectedEdge E j) :=
    fun ⟨j, hj⟩ => hv _ (selectedEdge_mem E j) hj
  simp [componentIndex, h]

theorem componentIndex_side
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (j : Fin E.card) (v : Fin D.components)
    (hv : v ∈ U (selectedEdge E j)) : componentIndex D U E v = some j := by
  let h : ∃ i : Fin E.card, v ∈ U (selectedEdge E i) := ⟨j, hv⟩
  have hchoose : h.choose = j := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ (selectedEdge_mem E h.choose)
      _ (selectedEdge_mem E j) ((selectedEdge_injective E).ne hne)) h.choose_spec hv
  rw [componentIndex, dite_eq_left h, hchoose]

/-- The label of a retained leaf determines membership in its entire side. -/
theorem componentIndex_eq_some_iff
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (j : Fin E.card) (v : Fin D.components) :
    componentIndex D U E v = some j ↔ v ∈ U (selectedEdge E j) := by
  constructor
  · intro heq
    unfold componentIndex at heq
    split at heq
    · rename_i h
      have hh := Option.some.inj heq
      exact hh ▸ h.choose_spec
    · cases heq
  · exact componentIndex_side D U E hdisj j v

/-- Labels agree precisely on vertices with the same retained-side memberships. -/
theorem componentIndex_eq_iff_same_side
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    {v w : Fin D.components} :
    componentIndex D U E v = componentIndex D U E w ↔
      ∀ e ∈ E, v ∈ U e ↔ w ∈ U e := by
  constructor
  · intro h e he
    obtain ⟨j, rfl⟩ := selectedEdge_surjective E e he
    rw [← componentIndex_eq_some_iff D U E hdisj j v, h,
      componentIndex_eq_some_iff D U E hdisj j w]
  · intro h
    by_cases hm : ∃ e ∈ E, v ∈ U e
    · obtain ⟨e, he, hv⟩ := hm
      obtain ⟨j, rfl⟩ := selectedEdge_surjective E e he
      rw [componentIndex_side D U E hdisj j v hv,
        componentIndex_side D U E hdisj j w ((h _ he).mp hv)]
    · have hn (e : Fin k) (he : e ∈ E) : v ∉ U e := fun hv => hm ⟨e, he, hv⟩
      rw [componentIndex_center D U E v hn,
        componentIndex_center D U E w (fun e he hw => hn e he ((h e he).mpr hw))]

/-- The label fibers are the actual connected components of the high-edge graph. -/
theorem componentIndex_eq_iff_high_reachable
    (hconnected : D.ConnectedWithin Finset.univ) (hside : ∀ e, D.IsSide e (U e))
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (v w : Fin D.components) :
    componentIndex D U E v = componentIndex D U E w ↔ (highCutGraph D E).Reachable v w :=
  (componentIndex_eq_iff_same_side D U E hdisj).trans
    (highCutGraph_reachable_iff D U E hconnected hside v w).symm

/-- Each retained edge meets its own leaf component and the root component. -/
theorem componentIndex_retained_parent_child
    (hside : ∀ e, D.IsSide e (U e))
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f)) (j : Fin E.card) :
    componentIndex D U E (parentEnd D U (selectedEdge E j)) = none ∧
      componentIndex D U E (childEnd D U (selectedEdge E j)) = some j := by
  let e := selectedEdge E j
  obtain ⟨hchild, hparent⟩ := child_mem_parent_not D U hside e
  refine ⟨componentIndex_center D U E _ ?_, componentIndex_side D U E hdisj j _ hchild⟩
  intro i hi
  by_cases hie : i = e
  · subst i
    exact hparent
  · intro hp
    have hn := Finset.disjoint_left.mp
      (hdisj e (selectedEdge_mem E j) i hi (Ne.symm hie)) hchild
    have hsame := side_mem_iff_of_ne D i e (U i) (hside i) (Ne.symm hie)
    rcases parent_child_endpoints D U e with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · rw [h₀, h₁] at hsame
      exact hn (hsame.mp hp)
    · rw [h₀, h₁] at hsame
      exact hn (hsame.mpr hp)

/-- The two original endpoint slots have labels `none` and `some j`. -/
theorem componentIndex_retained_endpoints
    (hside : ∀ e, D.IsSide e (U e))
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f)) (j : Fin E.card) :
    (componentIndex D U E (D.edgeVertex (selectedEdge E j, 0)) = none ∧
      componentIndex D U E (D.edgeVertex (selectedEdge E j, 1)) = some j) ∨
    (componentIndex D U E (D.edgeVertex (selectedEdge E j, 1)) = none ∧
      componentIndex D U E (D.edgeVertex (selectedEdge E j, 0)) = some j) := by
  have h := componentIndex_retained_parent_child D U E hside hdisj j
  rcases parent_child_endpoints D U (selectedEdge E j) with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · exact Or.inl ⟨h₀ ▸ h.1, h₁ ▸ h.2⟩
  · exact Or.inr ⟨h₁ ▸ h.1, h₀ ▸ h.2⟩

private theorem componentCopy_center (a : Option (Fin E.card) → ℂ) (v : Fin D.components)
    (hv : ∀ e ∈ E, v ∉ U e) : componentCopy D U E a v = a none :=
  congrArg a (componentIndex_center D U E v hv)

private theorem componentCopy_side
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (a : Option (Fin E.card) → ℂ) (j : Fin E.card) (v : Fin D.components)
    (hv : v ∈ U (selectedEdge E j)) : componentCopy D U E a v = a (some j) :=
  congrArg a (componentIndex_side D U E hdisj j v hv)

private theorem componentCopy_injective
    (hside : ∀ e, D.IsSide e (U e)) (root : Fin D.components)
    (hroot : ∀ e ∈ E, root ∉ U e)
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f)) :
    Function.Injective (componentCopy D U E) := by
  intro a b hab
  funext j
  cases j with
  | none =>
    have hh := congrFun hab root
    rw [componentCopy_center D U E a root hroot, componentCopy_center D U E b root hroot] at hh
    exact hh
  | some i =>
    let v := childEnd D U (selectedEdge E i)
    have hv : v ∈ U (selectedEdge E i) := (child_mem_parent_not D U hside _).1
    have hh := congrFun hab v
    rw [componentCopy_side D U E hdisj a i v hv, componentCopy_side D U E hdisj b i v hv] at hh
    exact hh

/-- The physical energy on all original edges is exactly the star energy.
Every high edge sees the same copied value at both ends. -/
theorem componentCopy_energy
    (hside : ∀ e, D.IsSide e (U e))
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (kappa : Fin k → ℝ) (a : Option (Fin E.card) → ℂ) :
    (∑ e : Fin k, kappa e * ‖componentCopy D U E a (D.edgeVertex (e, 0)) -
      componentCopy D U E a (D.edgeVertex (e, 1))‖ ^ 2) =
      ∑ j, kappa (selectedEdge E j) * ‖a (some j) - a none‖ ^ 2 := by
  classical
  let f := fun e => kappa e * ‖componentCopy D U E a (D.edgeVertex (e, 0)) -
    componentCopy D U E a (D.edgeVertex (e, 1))‖ ^ 2
  have hs : (∑ e, f e) = ∑ e ∈ E, f e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ E)
    intro e _ he
    have hsame := (componentIndex_eq_iff_same_side D U E hdisj).mpr
      (fun j hj => side_mem_iff_of_ne D j e (U j) (hside j) (fun h => he (h ▸ hj)))
    simp [f, componentCopy, hsame]
  change (∑ e, f e) = _
  rw [hs, ← selectedEdge_sum E]
  apply Finset.sum_congr rfl
  intro j _
  let e := selectedEdge E j
  change kappa e * ‖a (componentIndex D U E (D.edgeVertex (e, 0))) -
    a (componentIndex D U E (D.edgeVertex (e, 1)))‖ ^ 2 = _
  rcases componentIndex_retained_endpoints D U E hside hdisj j with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · rw [h₀, h₁, norm_sub_rev]
  · rw [h₀, h₁]

/-- Weighted mass accumulates over the complete high-edge components. -/
theorem componentCopy_mass
    (hdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint (U e) (U f))
    (m : Fin D.components → ℝ) (a : Option (Fin E.card) → ℂ) :
    (∑ v, m v * ‖componentCopy D U E a v‖ ^ 2) =
      (∑ v ∈ Finset.univ \ E.biUnion U, m v) * ‖a none‖ ^ 2 +
        ∑ j, (∑ v ∈ U (selectedEdge E j), m v) * ‖a (some j)‖ ^ 2 := by
  classical
  let f := fun v => m v * ‖componentCopy D U E a v‖ ^ 2
  calc
    (∑ v, f v) = (∑ v ∈ Finset.univ \ E.biUnion U, f v) + ∑ v ∈ E.biUnion U, f v := by
      exact (Finset.sum_sdiff (Finset.subset_univ (E.biUnion U))).symm
    _ = (∑ v ∈ Finset.univ \ E.biUnion U, m v) * ‖a none‖ ^ 2 +
        ∑ j, (∑ v ∈ U (selectedEdge E j), m v) * ‖a (some j)‖ ^ 2 := by
      congr 1
      · rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        have hn (e : Fin k) (he : e ∈ E) : v ∉ U e :=
          fun h => (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨e, he, h⟩)
        simp only [f, componentCopy_center D U E a v hn]
      · rw [Finset.sum_biUnion hdisj, ← selectedEdge_sum E]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        simp only [f, componentCopy_side D U E hdisj a j v hv]

end Graph

section Physical

universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal
open MeasureTheory WP.RandomGeometry WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.OriginalNativeMassPartition WP.V5.Stage1.RetainedGraphTrial
open WP.V5.Stage1.ActualLowSpaceJ WP.V5.Stage1.ActualNativeCoreTrace
open WP.V5.Stage1.OriginalNativeSidePairs WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Task2.CriticalMoving WP.V5.Spectral.ComplexStar WP.V5.Spectral.SupercriticalStar
open WP.V5.Stage1.OriginalCollarEnergy WP.V5.Stage1.OriginalNativeBoundarySlots

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance copyDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance copyFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple
  (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint
  (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀

variable (p : Fin (T.cut o).components → ℍ)
  (hp : ∀ c, p c ∈ cutOpen l.group
    (cutClasses (BorderedGeometry.surface (A.model g n X)) (AC.complete_domain g n X)
      (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)))
  (hY : ∀ c, sourceImage (A.model g n X) (AC.complete_domain g n X) l
      (cutClasses (BorderedGeometry.surface (A.model g n X)) (AC.complete_domain g n X)
        (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)) (p c) =
    (CutComponentRealization.piece (Cuts.cut o X κ hκ) c).point ''
      intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ hκ) c).model)
  (U : Fin k → Finset (Fin (T.cut o).components)) (b tau : ℝ)

local notation "K" => actualTrimmedAmbient l.group F b
local notation "E" => retainedSourceEdges A T AC o X κ l p U K b tau
local notation "m₀" => nativeRetainedRootMass A T AC o X κ l p U b tau
local notation "m★" => nativeRetainedLeafMass A T AC o X κ l p U b tau
local notation "κ★" => nativeRetainedConductance A T AC o X κ l p U b tau

/-- Copy an actual retained-star vector to the caller's entire high-edge
components and index it by the physical cut cells of the original quotient. -/
def retainedComponentFactoryCopy :
    (Option (Fin (E).card) → ℂ) →ₗ[ℂ] (GlobalFactory.Components l.group F → ℂ) :=
  (originalFactoryVector A T AC Cuts o X κ hκ l p hp hY).comp (componentCopy (T.cut o) U E)

local notation "L" => retainedComponentFactoryCopy A T AC Cuts o X κ hκ l p hp hY U b tau

set_option maxHeartbeats 2000000 in
-- The component masses are reindexed through the native cut and the physical factory.
/-- The copy is injective and preserves the actual star mass and energy
forms. Each retained side may contain an arbitrary high-edge tree. -/
theorem retainedComponentFactoryCopy_mass_energy
    (e : ∀ c, SameImageCompletionData (Q (p c) (hp c)) (R c))
    (root : Fin (T.cut o).components) (hlength : ∀ c ∈ F, Classes.length l.group c < b)
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) :
    let hf := source_lift_finite_area (B).surface hc l
    let := GlobalFactory.finite_components l.group F hf HS HD
    let := Fintype.ofFinite (GlobalFactory.Components l.group F)
    Function.Injective L ∧ ∀ a : Option (Fin (E).card) → ℂ,
      (∑ v : GlobalFactory.Components l.group F,
        (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v ∩ K)).toReal *
          ‖L a v‖ ^ 2) = m₀ * ‖a none‖ ^ 2 + ∑ j, m★ j * ‖a (some j)‖ ^ 2 ∧
      (∑ c : F, conductance (Classes.length l.group c.val)
        (physicalTrimmingRadius (Classes.length l.group c.val) b) *
        ‖L a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c, false)).1) -
          L a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c, true)).1)‖ ^ 2) =
        ∑ j, κ★ j * ‖a (some j) - a none‖ ^ 2 := by
  classical
  let hf := source_lift_finite_area (B).surface hc l
  let := GlobalFactory.finite_components l.group F hf HS HD
  let := Fintype.ofFinite (GlobalFactory.Components l.group F)
  dsimp only
  have hroot' (i : Fin k) (_ : i ∈ E) : root ∉ U i := hroot i
  have hdisj := disjoint_retained_sides (T.cut o) U E hside root hroot' hnest
  constructor
  · intro a d had
    apply componentCopy_injective (T.cut o) U E hside root hroot' hdisj
    funext c
    have he := congrFun had (originalNativeComponentsEquiv A T AC o X κ hκ l
      (Cuts.cut o X κ hκ) p hp hY c)
    simpa only [retainedComponentFactoryCopy, LinearMap.comp_apply,
      originalFactoryVector_apply] using he
  · intro a
    let v := componentCopy (T.cut o) U E a
    have hcopy : L a = originalFactoryVector A T AC Cuts o X κ hκ l p hp hY v := rfl
    constructor
    · let area (c : Fin (T.cut o).components) :=
        ConvexDomain.canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
          ((closedPieceAmbientMap l.group F (p c)) ⁻¹' K)
      let m := fun c => (area c).toReal
      have hSum : ∑ c, area c = OrbitSurface.area l.group K :=
        (original_native_trimmed_mass_partition A T AC o X κ hκ l (Cuts.cut o X κ hκ)
          p hp hY b hlength).1
      have hfinite (c : Fin (T.cut o).components) : area c ≠ ⊤ := by
        apply ne_top_of_le_ne_top hf
        apply le_trans ?_ (measure_mono (Set.subset_univ K))
        rw [← hSum]
        exact Finset.single_le_sum (f := area) (fun _ _ => zero_le) (Finset.mem_univ c)
      have hm (j : Fin (E).card) : (∑ c ∈ U (selectedEdge E j), m c) = m★ j :=
        (ENNReal.toReal_sum (fun c _ => hfinite c)).symm
      have hm₀ := native_retained_central_component_mass_eq A T AC Cuts o X κ hκ l
        p hp hY U root b tau hlength hside hroot hnest
      change (∑ c ∈ centralHighVertices (T.cut o) E root, m c) = m₀ at hm₀
      rw [centralHighVertices_eq_complement (T.cut o) U E (T.cut_connected o)
        hside root hroot'] at hm₀
      rw [hcopy, originalFactoryVector_mass A T AC Cuts o X κ hκ l p hp hY K
        (actualTrimmedAmbient_measurable l.group F b) v]
      change (∑ c, m c * ‖v c‖ ^ 2) = _
      rw [componentCopy_mass (T.cut o) U E hdisj m a, hm₀]
      congr 1
      exact Finset.sum_congr rfl (fun j _ => congrArg (· * ‖a (some j)‖ ^ 2) (hm j))
    · rw [hcopy, originalFactoryVector_energy A T AC Cuts o X κ hκ l p hp hY e b v]
      exact componentCopy_energy (T.cut o) U E hside hdisj
        (fun i => conductance (H.length (κ i)) (physicalTrimmingRadius (H.length (κ i)) b)) a

set_option maxHeartbeats 2000000 in
-- The exact mass and energy identities are used inside the physical min–max subspace.
include Cuts hκ hp hY in
/-- The lower cutoff comparison of Q.14 on the original quotient and its
retained star. No isolated-leaf or single-vertex-root assumption is needed. -/
theorem retained_star_count_le_original_spectrum
    (root : Fin (T.cut o).components) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hlength : ∀ i, H.length (κ i) < b)
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hroot : ∀ i, root ∉ U i)
    (hnest : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) (hm₀ : 0 < m₀)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
    (hnoncompact : ¬ IsCompact (Set.univ : Set (ActualPDE.Surface l.group)))
    (t : ℝ) (ht : 0 ≤ t) (ht4 : t < 1 / 4) :
    (starPositiveCount m₀ m★ κ★ t : ℝ≥0∞) ≤
      ActualOperator.lowEnergyMeasure l.group hG {i | i.val ≤ t} := by
  classical
  obtain rfl | ht := ht.eq_or_lt
  · have hzero : starPositiveCount m₀ m★ κ★ 0 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro i _ hi
      exact (not_le_of_gt hi.1) hi.2
    rw [hzero, Nat.cast_zero]
    exact zero_le
  let hf := source_lift_finite_area (B).surface hc l
  let : IsFiniteMeasure (ActualPDE.surfaceArea l.group) := ⟨lt_top_iff_ne_top.mpr hf⟩
  let := GlobalFactory.finite_components l.group F hf HS HD
  let := Fintype.ofFinite (GlobalFactory.Components l.group F)
  have hF : ∀ c ∈ F, Classes.length l.group c < b := by
    intro c hc'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc'
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlength i
  obtain ⟨e⟩ := same_caller_native_completions A T AC Cuts o X κ hκ l p hp hY
  have hcopy := retainedComponentFactoryCopy_mass_energy A T AC Cuts o X κ hκ l
    p hp hY U b tau e root hF hside hroot hnest
  have hpos := actual_selected_masses_conductances_pos A T AC o X κ l p U b tau hlength
  obtain ⟨V, hfinite, hconst, hdim, hRayleigh⟩ :=
    complex_star_positive_subspace_with_constant m₀ m★ κ★ hm₀ hpos.1 hpos.2 t ht.le
  let : FiniteDimensional ℂ V := hfinite
  let J := (L).comp V.subtype
  let W := LinearMap.range J
  have hJ : Function.Injective J := by
    intro x y hxy
    exact Subtype.ext (hcopy.1 hxy)
  have hdimW : Module.finrank ℂ W = starPositiveCount m₀ m★ κ★ t + 1 :=
    (LinearMap.finrank_range_of_inj hJ).trans hdim
  have hconstW : (fun _ => (1 : ℂ)) ∈ W := ⟨⟨fun _ => 1, hconst⟩, rfl⟩
  have hW : ∀ a ∈ W,
      (∑ c : F, conductance (Classes.length l.group c.val)
        (physicalTrimmingRadius (Classes.length l.group c.val) b) *
        ‖a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c, false)).1) -
          a (((MarkedCut.globalSideEquiv l.group F HS HD).symm (c, true)).1)‖ ^ 2) ≤
        t * ∑ v : GlobalFactory.Components l.group F,
          (OrbitSurface.area l.group (GlobalFactory.componentImage l.group F v ∩ K)).toReal *
            ‖a v‖ ^ 2 := by
    rintro a ⟨v, rfl⟩
    have hh := hcopy.2 (v : Option (Fin (E).card) → ℂ)
    rw [show J v = L (v : Option (Fin (E).card) → ℂ) from rfl, hh.1, hh.2]
    exact hRayleigh v v.property
  have hcount := actual_physical_subquarter_graph_count l.group F HS HD hG hnoncompact hf
    b hb hF hsmall W hconstW t ht ht4 hW
  rw [hdimW, Nat.add_sub_cancel] at hcount
  rw [PointPrefix.actual_lowEnergy_prefix_eq_point l.group hG t ht4]
  exact hcount

end Physical

end WP.V5.Stage1.PruningRetainedStarLower
