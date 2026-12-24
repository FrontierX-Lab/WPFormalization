import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentBranchFormula
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramOrbit
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedObservables
import Papers.WP.Proof.Geometry.ActualPieceCollarIncidence.ActualPieceTrimmedMassPositive

/-! The exact attachment norm is independent of the enumeration of all
short planar waists on the original surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w z

open Set MeasureTheory Finset
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualCoreMean WP.V5.Stage1.OriginalNativeMassPartition
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.PruningTrimmedLengths
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.RootLeafIsolation
open WP.V5.Stage1.LeafNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.RandomGeometry.PlanarCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}

private def primitiveNested (e f : H.Primitive g n X) : Prop :=
  ∃ S₁ S₂, H.planarSide e = some S₁ ∧ H.planarSide f = some S₂ ∧ S₁ ⊂ S₂

private theorem primitiveNested_iff {e f : H.Primitive g n X} {S₁ S₂ : Finset (Fin n)}
    (he : H.planarSide e = some S₁) (hf : H.planarSide f = some S₂) :
    primitiveNested e f ↔ S₁ ⊂ S₂ := by
  constructor
  · rintro ⟨U, V, hu, hv, h⟩
    rwa [Option.some.inj (hu.symm.trans he), Option.some.inj (hv.symm.trans hf)] at h
  · exact fun h => ⟨S₁, S₂, he, hf, h⟩

private theorem reindex_nonnested {I J : Type*} (e : I ≃ J) (E : Finset I) (E' : Finset J)
    (hE : ∀ i, i ∈ E ↔ e i ∈ E') (R : J → J → Prop) :
    (∀ i ∈ E, ∀ j ∈ E, ¬ R (e i) (e j)) ↔ ∀ i ∈ E', ∀ j ∈ E', ¬ R i j := by
  constructor
  · intro h i hi j hj
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    exact h i ((hE i).mpr hi) j ((hE j).mpr hj)
  · intro h i hi j hj
    exact h (e i) ((hE i).mp hi) (e j) ((hE j).mp hj)

private def intrinsicAttachmentGram (X : G.Moduli g n (fun _ => 0))
    (δ b τ total : ℝ) : ℝ≥0∞ := by
  classical
  let W := pruningWaists (H := H) X δ
  let q : Fin W.card → H.Primitive g n X := fun j => (W.equivFin.symm j).val
  let E := Finset.univ.filter fun j => q j ∈ retainedPruningWaists (H := H) X b τ δ
  let nested := fun i j => primitiveNested (q i) (q j)
  let mass := fun j => trimmedCapMassFromPrimitives H W b (q j)
  let cond := fun j => conductance (H.length (q j)) (physicalTrimmingRadius (H.length (q j)) b)
  let center := total - ∑ j ∈ E, mass j
  exact ENNReal.ofReal (if (∀ i ∈ E, ∀ j ∈ E, ¬ nested i j) ∧ total / 2 ≤ center then
    branchAttachmentGramNorm E nested mass cond center else 0)

variable (T : MulticurveTopology.{u, v, w, z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (X : G.Moduli g n (fun _ => 0))
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance intrinsicDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance intrinsicFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "classCut" =>
  cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l

open Classical in
private def intrinsicTrimmedTotal (δ b : ℝ) : ℝ :=
  (OrbitSurface.area l.group (actualTrimmedAmbient l.group
    (classCut ((pruningWaists (H := H) X δ).image (A.primitiveEquiv g n X))) b)).toReal

set_option maxHeartbeats 2400000 in
-- The same source partition computes the branch and central masses.
open Classical in
private theorem nativeCutAttachmentGram_eq_intrinsic {k : ℕ} (o : T.Orbit g n k)
    (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
    (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group (classCut (physicalCut A X κ)))
    (hY : ∀ c, sourceImage B hc l (classCut (physicalCut A X κ)) (p c) =
      (CutComponentRealization.piece (Cuts.cut o X κ ho) c).point ''
        intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ ho) c).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0)
    (root : Fin (T.cut o).components) (hroot : ∀ i, root ∉ U i)
    (hlabel : ∀ i, H.planarSide (κ i) = some ((T.cut o).cuspSet (U i)))
    (δ b τ : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hlen : ∀ j, H.length (κ j) < b)
    (hcomplete : Finset.univ.image κ = pruningWaists (H := H) X δ) :
    nativeCutAttachmentGram T A AC o X κ l p U b τ =
      intrinsicAttachmentGram (H := H) X δ b τ (intrinsicTrimmedTotal T A AC X l δ b) := by
  classical
  let D := T.cut o
  let F₀ := physicalCut A X κ
  let F := classCut F₀
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let m := fun v => (nativeMaskedMeasure A T AC o X κ l p b v).real univ
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let area := fun j => canonicalArea (pieceGroup l.group F (p j)) (pieceDomain l.group F (p j))
    ((closedPieceAmbientMap l.group F (p j)) ⁻¹' K)
  let W := pruningWaists (H := H) X δ
  let q : Fin W.card → H.Primitive g n X := fun j => (W.equivFin.symm j).val
  let E' := Finset.univ.filter fun j => q j ∈ retainedPruningWaists (H := H) X b τ δ
  let R := fun i j => primitiveNested (q i) (q j)
  let M := fun j => trimmedCapMassFromPrimitives H W b (q j)
  let C := fun j => conductance (H.length (q j)) (physicalTrimmingRadius (H.length (q j)) b)
  let total := intrinsicTrimmedTotal T A AC X l δ b
  let center := total - ∑ j ∈ E', M j
  have hshape : F₀ = W.image (A.primitiveEquiv g n X) := by
    change F₀ = (pruningWaists (H := H) X δ).image (A.primitiveEquiv g n X)
    rw [← hcomplete, Finset.image_image]
    rfl
  have htotal : (OrbitSurface.area l.group K).toReal = total := by
    simp only [K, F, total, intrinsicTrimmedTotal, hshape, W]
  have hW (i : Fin k) : κ i ∈ W := by
    change κ i ∈ pruningWaists (H := H) X δ
    rw [← hcomplete]
    exact Finset.mem_image_of_mem κ (Finset.mem_univ i)
  have hBij : Function.Bijective (fun i => (⟨κ i, hW i⟩ : W)) := by
    constructor
    · intro i j h
      exact T.orbit_injective o X κ ho (congrArg Subtype.val h)
    · intro j
      have hj : j.val ∈ pruningWaists (H := H) X δ := j.property
      rw [← hcomplete] at hj
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hj
      exact ⟨i, Subtype.ext hi⟩
  let eqv : Fin k ≃ Fin W.card :=
    (Equiv.ofBijective (fun i => (⟨κ i, hW i⟩ : W)) hBij).trans W.equivFin
  have hq (i : Fin k) : q (eqv i) = κ i := by simp [q, eqv]
  have hEimage : E.image κ = retainedPruningWaists (H := H) X b τ δ :=
    original_retained_waists_eq_intrinsic T A AC Cuts o X κ ho l p hp hY U hside hgen root hroot
      hlabel b τ δ hsmall hlen hcomplete
  have hE (i : Fin k) : i ∈ E ↔ eqv i ∈ E' := by
    simp only [E', Finset.mem_filter, Finset.mem_univ, true_and, hq, ← hEimage]
    exact ⟨fun hi => Finset.mem_image_of_mem κ hi, fun hi => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
      rwa [T.orbit_injective o X κ ho heq] at hj⟩
  have hR (i j : Fin k) : U i ⊂ U j ↔ R (eqv i) (eqv j) := by
    have hCusp := primitiveNested_iff (hlabel i) (hlabel j)
    simp only [R, hq, hCusp]
    constructor
    · exact strict_cusp_subset_of_planar_side_subset D (T.cut_stable o) i j _ _
        (hside i) (hgen i) (hside j) (hgen j)
    · intro hh
      have hne : i ≠ j := fun h => (Finset.ssubset_iff_subset_ne.mp hh).2 (congrArg
        (fun x => D.cuspSet (U x)) h)
      have hi := (internal_edge_iff_strict_nested_cusps D U hside hgen (T.cut_stable o)
        root hroot i j).mpr hh
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨side_subset_of_internal_edge D root i j _ _ (hside i) (hside j)
          (hroot i) (hroot j) hi, distinct_sides_ne D i j _ _ (hside i) (hside j) hne⟩
  have hnest : (∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) ↔ ∀ i ∈ E', ∀ j ∈ E', ¬ R i j := by
    simp only [hR]
    exact reindex_nonnested eqv E E' hE R
  have hF : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
      (A.primitiveEquiv g n X (κ i))) < b
    rw [primitiveEquiv_length, A.length_eq]
    exact hlen i
  have hmass (i : Fin D.components) : m i = (area i).toReal :=
    nativeMaskedMeasure_mass A T AC o X κ l p b i
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l F₀
    (physicalCut_simple A T AC o X κ ho)
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l F₀
    (physicalCut_disjoint A T AC o X κ ho)
  let finite := source_lift_finite_area (B).surface hc l
  have hfinite (i : Fin D.components) : area i ≠ ⊤ :=
    ne_top_of_le_ne_top (finiteCutQuotientSurface l.group finite F hs hd (p i) (hp i)).finite_area
      (measure_mono (subset_univ _))
  have hm (i : Fin D.components) : 0 < m i := by
    rw [hmass]
    exact ENNReal.toReal_pos
      (actual_piece_trimmed_mass_pos l.group F hs hd (p i) (hp i) finite b hb hF hsmall).ne'
      (hfinite i)
  have hSum : ∑ i, m i = total := by
    simp_rw [hmass]
    exact (original_native_trimmed_mass_partition A T AC o X κ ho l (Cuts.cut o X κ ho)
      p hp hY b hF).2.trans htotal
  have hBranch (e : Fin k) : ∑ i ∈ U e, m i = M (eqv e) := by
    simp only [M, hq, hmass]
    rw [← ENNReal.toReal_sum (fun j _ => hfinite j)]
    exact (original_native_planar_trimmed_branch_mass_eq_primitives A T AC Cuts o X κ ho l
      p hp hY U hside hgen root hroot hlabel b hsmall hlen e).trans
        (congrArg (fun Z => trimmedCapMassFromPrimitives H Z b (κ e)) hcomplete)
  have hCond (e : Fin k) : c e = C (eqv e) := by simp [c, C, hq]
  have hEval : nativeCutAttachmentGram T A AC o X κ l p U b τ =
      ENNReal.ofReal (if (∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j) ∧
        total / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ then
          originalAttachmentGramNorm D U E (componentIndex D U E) m c else 0) := by
    simp only [nativeCutAttachmentGram, E, K, F, F₀, D, m, c, ← htotal]
  rw [hEval]
  change _ = ENNReal.ofReal (if (∀ i ∈ E', ∀ j ∈ E', ¬ R i j) ∧ total / 2 ≤ center then
    branchAttachmentGramNorm E' R M C center else 0)
  by_cases hn : ∀ i ∈ E, ∀ j ∈ E, ¬ U i ⊂ U j
  · have hdj := disjoint_retained_sides D U E hside root (fun j _ => hroot j) hn
    have hMC : (∑ i ∈ Finset.univ \ E.biUnion U, m i) = center := by
      have hSum' := Finset.sum_sdiff (f := m) (Finset.subset_univ (E.biUnion U))
      rw [Finset.sum_biUnion hdj, hSum] at hSum'
      have hRsum : (∑ j ∈ E, ∑ i ∈ U j, m i) = ∑ j ∈ E', M j :=
        Finset.sum_equiv eqv hE (fun j _ => hBranch j)
      rw [hRsum] at hSum'
      exact eq_sub_of_add_eq hSum'
    have hCenter : (∑ i ∈ Finset.univ \ E.biUnion U, m i) =
        nativeRetainedRootMass A T AC o X κ l p U b τ := by
      simp only [hmass]
      rw [← centralHighVertices_eq_complement D U E (T.cut_connected o) hside root
        (fun j _ => hroot j)]
      exact native_retained_central_component_mass_eq A T AC Cuts o X κ ho l
        p hp hY U root b τ hF hside hroot hn
    rw [← hCenter, hMC]
    by_cases hgood : total / 2 ≤ center
    · rw [ite_eq_left ⟨hn, hgood⟩, ite_eq_left ⟨hnest.mp hn, hgood⟩]
      congr 1
      rw [originalAttachmentGramNorm_eq_branch_data D U E hside root hroot hn m hm c, hMC]
      have hR' : (fun i j => U i ⊂ U j) = fun i j => R (eqv i) (eqv j) :=
        funext fun i => funext fun j => propext (hR i j)
      rw [hR', funext hBranch, funext hCond]
      exact branchAttachmentGramNorm_reindex E' E eqv hE R M C center
    · simp [hgood]
  · simp [hn, hnest.not.mp hn]

set_option maxHeartbeats 1200000 in
-- Realize the orbit value and the intrinsic waists on the same source lift.
include Cuts in
private theorem pruningAttachmentGramValue_eq_intrinsic (hg : 1 ≤ g)
    (δ b τ : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b / 4)
    {k : ℕ} (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
    (hcard : (pruningWaists (H := H) X δ).card = k)
    (hplan : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (κ i) ≤ δ) :
    pruningAttachmentGramValue T o b τ (fun j => H.length (κ j)) =
      intrinsicAttachmentGram (H := H) X δ b τ (intrinsicTrimmedTotal T A AC X l δ b) := by
  classical
  let D := T.cut o
  let U := orbitPlanarSides D
  have hu (i : Fin k) : D.IsSide i (U i) ∧ D.SideGenus (U i) 0 := by
    obtain ⟨S, V, hV, hgen, _⟩ := hplan i
    exact orbitPlanarSides_isSide D i ⟨V, hV, hgen⟩
  have hside (i : Fin k) : D.IsSide i (U i) := (hu i).1
  have hgen (i : Fin k) : D.SideGenus (U i) 0 := (hu i).2
  obtain ⟨root, hr, _⟩ := exists_unique_genus_root D hg (T.cut_connected o)
    (T.cut_euler o) (fun i => ⟨U i, hside i, hgen i⟩)
  have hroot (i : Fin k) : root ∉ U i := root_not_mem_planar_side D (T.cut_connected o)
    (fun j => ⟨U j, hside j⟩) root (by omega) i (U i) (hside i) (hgen i)
  have hlabel (i : Fin k) : H.planarSide (κ i) = some (D.cuspSet (U i)) :=
    (T.planarSide_iff o X κ ho hg i _).mpr ⟨U i, hside i, hgen i, rfl⟩
  have hcomplete : Finset.univ.image κ = pruningWaists (H := H) X δ :=
    Finset.coe_injective (complete_pruning_tuple_range T hg κ ho hcard hplan hlen)
  have hlen' (i : Fin k) : H.length (κ i) < b := by
    linarith [H.length_pos (κ i), hlen i]
  choose p hp hY using fun j => exists_original_component_native_image A T AC o X
    κ ho l (Cuts.cut o X κ ho) j
  rw [pruningAttachmentGramValue_eq_nativeCutAttachmentGram T A AC Cuts o X κ ho l
    hg p hp hY U hside hgen b τ hsmall hlen']
  exact nativeCutAttachmentGram_eq_intrinsic T A AC Cuts X l o κ ho p hp hY U
    hside hgen root hroot hlabel δ b τ hb hsmall hlen' hcomplete

set_option maxHeartbeats 800000 in
-- The orbit supremum has a constant value on its eligible tuples.
include A AC Cuts l in
/-- The Borel complete-orbit observable equals the exact attachment norm
of each complete original ordered layout on the same surface. -/
theorem completePruningAttachmentGram_eq_of_complete (hg : 1 ≤ g)
    (δ b τ : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b / 4)
    {k : ℕ} (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
    (hcard : (pruningWaists (H := H) X δ).card = k)
    (hplan : ∀ i, ∃ S, (T.cut o).PlanarSide i S) (hlen : ∀ i, H.length (κ i) ≤ δ) :
    completePruningAttachmentGram T δ b τ X =
      pruningAttachmentGramValue T o b τ (fun j => H.length (κ j)) := by
  classical
  apply le_antisymm
  · unfold completePruningAttachmentGram completePruningOrbitSup
    apply iSup_le
    intro r
    apply iSup_le
    intro o'
    apply iSup_le
    intro f
    split
    next h =>
      change pruningAttachmentGramValue T o' b τ (fun i => H.length (f.val i)) ≤ _
      rw [pruningAttachmentGramValue_eq_intrinsic T A AC Cuts X l hg δ b τ hb hsmall hδ o'
        f.val f.property h.1 h.2.1 h.2.2,
        pruningAttachmentGramValue_eq_intrinsic T A AC Cuts X l hg δ b τ hb hsmall hδ o
          κ ho hcard hplan hlen]
    next _ => exact zero_le
  · unfold completePruningAttachmentGram completePruningOrbitSup
    refine le_iSup_of_le k (le_iSup_of_le o (le_iSup_of_le ⟨κ, ho⟩ ?_))
    rw [ite_eq_left ⟨hcard, hplan, hlen⟩]

/-- Every physical realization of a complete original cut gives exactly
the same gated Borel attachment norm on the original WP space. -/
theorem completePruningAttachmentGram_eq_nativeCutAttachmentGram (hg : 1 ≤ g)
    (δ b τ : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b / 4)
    {k : ℕ} (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (ho : T.orbitMem o X κ)
    (hcard : (pruningWaists (H := H) X δ).card = k) (hlen : ∀ i, H.length (κ i) ≤ δ)
    (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen l.group (classCut (physicalCut A X κ)))
    (hY : ∀ c, sourceImage B hc l (classCut (physicalCut A X κ)) (p c) =
      (CutComponentRealization.piece (Cuts.cut o X κ ho) c).point ''
        intrinsicInterior (CutComponentRealization.piece (Cuts.cut o X κ ho) c).model)
    (U : Fin k → Finset (Fin (T.cut o).components))
    (hside : ∀ i, (T.cut o).IsSide i (U i)) (hgen : ∀ i, (T.cut o).SideGenus (U i) 0) :
    completePruningAttachmentGram T δ b τ X = nativeCutAttachmentGram T A AC o X κ l p U b τ := by
  have hPlan (i : Fin k) : ∃ S, (T.cut o).PlanarSide i S :=
    ⟨(T.cut o).cuspSet (U i), U i, hside i, hgen i, rfl⟩
  have hlen' (i : Fin k) : H.length (κ i) < b := by
    linarith [H.length_pos (κ i), hlen i]
  exact (completePruningAttachmentGram_eq_of_complete T A AC Cuts X l hg δ b τ hb hsmall hδ o
    κ ho hcard hPlan hlen).trans (pruningAttachmentGramValue_eq_nativeCutAttachmentGram
      T A AC Cuts o X κ ho l hg p hp hY U hside hgen b τ hsmall hlen')

end WP.V5.Stage1.PruningAttachment
