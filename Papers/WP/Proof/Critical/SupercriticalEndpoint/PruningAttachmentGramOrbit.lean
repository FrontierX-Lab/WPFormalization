import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentGramMeasurable
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningOrbitObservables
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningTrimmedLengths
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedCentralComponent
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Native

/-! The Borel complete-orbit observable using the exact Q.7 cut data. -/

noncomputable section
set_option autoImplicit false
universe u v w z

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP.External WP.V5.EndpointCuts WP.RandomGeometry.PlanarCut
open WP.V5.Stage1.PruningRetainedGoodEvent WP.V5.Stage1.PruningTrimmedLengths
open WP.V5.Stage1.FermiCollar

/-- The conductance as a Borel function of the actual waist length, with
the full-collar resistance written in its elementary form. -/
def conductanceFromLength (b ell : ℝ) : ℝ :=
  ell / (2 * Real.arctan (Real.sqrt (b ^ 2 - ell ^ 2) / ell))

theorem measurable_conductanceFromLength (b : ℝ) : Measurable (conductanceFromLength b) := by
  unfold conductanceFromLength
  have h : Measurable (fun ell : ℝ => Real.sqrt (b ^ 2 - ell ^ 2)) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_id.pow_const 2))
  exact measurable_id.div (measurable_const.mul
    (Real.continuous_arctan.measurable.comp (h.div measurable_id)))

theorem conductanceFromLength_eq (b ell : ℝ) (hell : 0 < ell) (hb : ell ≤ b) :
    conductanceFromLength b ell = conductance ell (physicalTrimmingRadius ell b) := by
  rw [conductanceFromLength, conductance, fullResistance_at_physical_trimming ell b hell hb]

/-- The chosen planar side at each original edge whose topology has a
planar side. Completeness and the planar-side gate are checked by the orbit supremum. -/
def orbitPlanarSides {n r : ℕ} (D : MulticurveCutData n r) (e : Fin r) :
    Finset (Fin D.components) := by
  classical
  exact if h : ∃ U, D.IsSide e U ∧ D.SideGenus U 0 then h.choose else ∅

theorem orbitPlanarSides_isSide {n r : ℕ} (D : MulticurveCutData n r) (e : Fin r)
    (h : ∃ U, D.IsSide e U ∧ D.SideGenus U 0) :
    D.IsSide e (orbitPlanarSides D e) ∧ D.SideGenus (orbitPlanarSides D e) 0 := by
  classical
  simpa only [orbitPlanarSides, dite_eq_left h] using h.choose_spec

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H)
  {g n r : ℕ}

/-- In positive genus the choice of planar-side witnesses yields exactly
the actual family of original planar sides. -/
theorem orbitPlanarSides_eq_of_planar (hg : 1 ≤ g) (o : T.Orbit g n r)
    (U : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e))
    (hgen : ∀ e, (T.cut o).SideGenus (U e) 0) :
    orbitPlanarSides (T.cut o) = U := by
  classical
  let D := T.cut o
  let V := orbitPlanarSides D
  have hPlan (e : Fin r) : ∃ U, D.IsSide e U ∧ D.SideGenus U 0 :=
    ⟨U e, hside e, hgen e⟩
  have hCut (e : Fin r) : ∃ U, D.IsSide e U := ⟨U e, hside e⟩
  have hV (e : Fin r) : D.IsSide e (V e) ∧ D.SideGenus (V e) 0 :=
    orbitPlanarSides_isSide D e (hPlan e)
  obtain ⟨root, hr, _⟩ := exists_unique_genus_root D hg (T.cut_connected o) (T.cut_euler o) hPlan
  have hrPos : 0 < D.genus root := by omega
  have hUroot (e : Fin r) : root ∉ U e := root_not_mem_planar_side D (T.cut_connected o)
    hCut root hrPos e (U e) (hside e) (hgen e)
  have hVroot (e : Fin r) : root ∉ V e := root_not_mem_planar_side D (T.cut_connected o)
    hCut root hrPos e (V e) (hV e).1 (hV e).2
  funext e
  ext v
  have hu : (highCutGraph D {e}).Reachable root v ↔ v ∉ U e := by
    simpa [hUroot e] using highCutGraph_reachable_iff D U {e} (T.cut_connected o) hside root v
  have hv : (highCutGraph D {e}).Reachable root v ↔ v ∉ V e := by
    simpa [hVroot e] using highCutGraph_reachable_iff D V {e} (T.cut_connected o)
      (fun e => (hV e).1) root v
  simpa only [not_not] using not_congr (hv.symm.trans hu)

/-- The exact length-data attachment value on a fixed original orbit. -/
def pruningAttachmentGramValue (o : T.Orbit g n r) (b τ : ℝ) (ell : Fin r → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (cutAttachmentGramObservable (T.cut o) (orbitPlanarSides (T.cut o))
    (fun c => trimmedVertexMassFromLengths (T.cut o) c b ell)
    (fun e => conductanceFromLength b (ell e)) τ)

theorem measurable_pruningAttachmentGramValue (o : T.Orbit g n r) (b τ : ℝ) :
    Measurable (pruningAttachmentGramValue T o b τ) := by
  unfold pruningAttachmentGramValue
  exact ENNReal.measurable_ofReal.comp
    (measurable_cutAttachmentGramObservable (T.cut o) (orbitPlanarSides (T.cut o)) _ _ τ
      (Measurable.of_eval (fun c => (continuous_trimmedVertexMassFromLengths
        (T.cut o) c b).measurable))
      (Measurable.of_eval (fun e => (measurable_conductanceFromLength b).comp
        (measurable_pi_apply e))))

/-- The supremum over complete original orderings of the exact Q.7 values. -/
def completePruningAttachmentGram (δ b τ : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  completePruningOrbitSup T δ (fun o => pruningAttachmentGramValue T o b τ) X

theorem measurable_completePruningAttachmentGram (MI : MirzakhaniIntegration G H T)
    (δ b τ : ℝ) : Measurable (completePruningAttachmentGram T (g := g) (n := n) δ b τ) :=
  measurable_completePruningOrbitSup T MI δ _
    (fun o => measurable_pruningAttachmentGramValue T o b τ)

section Native

open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualCoreMean
open WP.V5.Stage1.OriginalNativeBoundarySlots WP.V5.Stage1.OriginalNativeMassPartition
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.NativeRetainedStar
open WP.V5.Stage1.PruningRetainedStarLower WP.V5.Stage1.LeafNeighborhood
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open scoped UpperHalfPlane MatrixGroups

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance gramOrbitDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance gramOrbitFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X κ ho)

/-- The physical Q.7 norm on an original ordered layout, extended by
zero off the non-nesting and central-mass event. -/
def nativeCutAttachmentGram (p : Fin (T.cut o).components → ℍ)
    (U : Fin r → Finset (Fin (T.cut o).components)) (b τ : ℝ) : ℝ≥0∞ := by
  classical
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let m := fun c => (nativeMaskedMeasure A T AC o X κ l p b c).real univ
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  exact ENNReal.ofReal (if (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
      (OrbitSurface.area l.group K).toReal / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ then
    originalAttachmentGramNorm (T.cut o) U E (componentIndex (T.cut o) U E) m c
  else 0)

set_option maxHeartbeats 2800000 in
-- The actual area, conductance, central mass and retention all use the same marked cut.
/-- The Borel orbit value equals the actual gated attachment norm for
any physical realization of that same original ordered cut. -/
theorem pruningAttachmentGramValue_eq_nativeCutAttachmentGram
    (hg : 1 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin r → Finset (Fin (T.cut o).components))
    (hside : ∀ e, (T.cut o).IsSide e (U e))
    (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (b τ : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hlen : ∀ j, H.length (κ j) < b) :
    pruningAttachmentGramValue T o b τ (fun j => H.length (κ j)) =
      nativeCutAttachmentGram T A AC o X κ l p U b τ := by
  classical
  obtain ⟨comp⟩ := same_caller_native_completions A T AC Cuts o X κ ho l p hp hY
  let K := actualTrimmedAmbient l.group F b
  let E := retainedSourceEdges A T AC o X κ l p U K b τ
  let m := fun c => (nativeMaskedMeasure A T AC o X κ l p b c).real univ
  let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
  let area := fun j => canonicalArea (pieceGroup l.group F (p j)) (pieceDomain l.group F (p j))
    ((closedPieceAmbientMap l.group F (p j)) ⁻¹' K)
  have hFull (c : Fin (T.cut o).components) : m c = (area c).toReal :=
    nativeMaskedMeasure_mass A T AC o X κ l p b c
  have hM : (fun j => trimmedVertexMassFromLengths (T.cut o) j b (fun e => H.length (κ e))) =
      m := by
    funext j
    rw [hFull j]
    exact (original_native_trimmed_vertex_mass_eq_lengths A T AC Cuts o X κ ho l j
      (p j) (hp j) (hY j) (comp j) b hsmall hlen).symm
  have hC : (fun j => conductanceFromLength b (H.length (κ j))) = c := by
    funext j
    exact conductanceFromLength_eq b _ (H.length_pos _) (hlen j).le
  have hFlen : ∀ d ∈ F, Classes.length l.group d < b := by
    intro d hd
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length, A.length_eq]
    exact hlen j
  have hP := original_native_trimmed_mass_partition A T AC o X κ ho l
    (Cuts.cut o X κ ho) p hp hY b hFlen
  have hArea : ∑ j, area j = OrbitSurface.area l.group K := hP.1
  have hTotal : ∑ j, m j = (OrbitSurface.area l.group K).toReal := by
    simp_rw [hFull]
    exact hP.2
  have hFinite (j : Fin (T.cut o).components) : area j ≠ ⊤ := by
    apply ne_top_of_le_ne_top (source_lift_finite_area (B).surface hc l)
    apply le_trans ?_ (measure_mono (subset_univ K))
    rw [← hArea]
    exact Finset.single_le_sum (f := area) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hBranch (e : Fin r) : nativeSideMass A T AC o X κ l p (U e) K =
      ∑ j ∈ U e, m j := by
    change (∑ j ∈ U e, area j).toReal = _
    rw [ENNReal.toReal_sum (fun j _ => hFinite j)]
    simp_rw [hFull]
  have hE : retainedEdgesOfMass (T.cut o) U m c τ = E := by
    ext j
    simp only [retainedEdgesOfMass, E, retainedSourceEdges, Finset.mem_filter,
      Finset.mem_univ, true_and, hBranch, c]
  rw [pruningAttachmentGramValue, orbitPlanarSides_eq_of_planar T hg o U hside hgen, hM, hC]
  unfold cutAttachmentGramObservable nativeCutAttachmentGram
  dsimp only
  rw [hE, hTotal]
  by_cases hn : ∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f
  · obtain ⟨root, hr, _⟩ := exists_unique_genus_root (T.cut o) hg (T.cut_connected o)
      (T.cut_euler o) (fun e => ⟨U e, hside e, hgen e⟩)
    have hRoot (e : Fin r) : root ∉ U e := root_not_mem_planar_side (T.cut o) (T.cut_connected o)
      (fun e => ⟨U e, hside e⟩) root (by omega) e (U e) (hside e) (hgen e)
    have hCenter := native_retained_central_component_mass_eq A T AC Cuts o X κ ho l
      p hp hY U root b τ hFlen hside hRoot hn
    dsimp only at hCenter
    rw [centralHighVertices_eq_complement (T.cut o) U E (T.cut_connected o)
      hside root (fun e _ => hRoot e)] at hCenter
    have eqCenter : (∑ j ∈ Finset.univ \ E.biUnion U, m j) =
        nativeRetainedRootMass A T AC o X κ l p U b τ := by
      simp_rw [hFull]
      exact hCenter
    rw [eqCenter]
  · have hf : ¬ ((∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
        (OrbitSurface.area l.group K).toReal / 2 ≤
          ∑ j ∈ Finset.univ \ E.biUnion U, m j) := fun h => hn h.1
    have hg' : ¬ ((∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) ∧
        (OrbitSurface.area l.group K).toReal / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ) :=
          fun h => hn h.1
    rw [ite_eq_right hf, ite_eq_right hg']

set_option maxHeartbeats 2500000 in
-- The least upper bound ranges over the original complete marked cut layouts.
/-- The measurable orbit supremum is the least upper bound of the physical
gated norms of all complete ordered layouts. Any common physical lift may
be used to realize those layouts. -/
theorem completePruningAttachmentGram_le_iff_native
    (hg : 1 ≤ g) (δ b τ : ℝ) (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b / 4)
    (bound : ℝ≥0∞) :
    completePruningAttachmentGram T δ b τ X ≤ bound ↔
      ∀ r' (o' : T.Orbit g n r') (f : Fin r' → H.Primitive g n X)
        (ho' : T.orbitMem o' X f),
        (pruningWaists (H := H) X δ).card = r' →
        (∀ e, ∃ S, (T.cut o').PlanarSide e S) →
        (∀ e, H.length (f e) ≤ δ) →
        let F' := cutClasses (BorderedGeometry.surface (A.model g n X)) hc
          (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X f)
        ∀ p : Fin (T.cut o').components → ℍ, (∀ c, p c ∈ cutOpen l.group F') →
          (∀ c, sourceImage B hc l F' (p c) =
            (CutComponentRealization.piece (Cuts.cut o' X f ho') c).point ''
              intrinsicInterior (CutComponentRealization.piece (Cuts.cut o' X f ho') c).model) →
          nativeCutAttachmentGram T A AC o' X f l p (orbitPlanarSides (T.cut o')) b τ ≤ bound := by
  classical
  constructor
  · intro hBound r' o' f ho' hr hp' hlen _F' p hp hY
    have hspec (e : Fin r') : (T.cut o').IsSide e (orbitPlanarSides (T.cut o') e) ∧
        (T.cut o').SideGenus (orbitPlanarSides (T.cut o') e) 0 := by
      obtain ⟨S, U, hs, hgU, _⟩ := hp' e
      exact orbitPlanarSides_isSide _ _ ⟨U, hs, hgU⟩
    rw [← pruningAttachmentGramValue_eq_nativeCutAttachmentGram T A AC Cuts o' X f ho' l
      hg p hp hY _ (fun e => (hspec e).1) (fun e => (hspec e).2)
      b τ hsmall (fun e => by linarith [H.length_pos (f e), hlen e])]
    refine le_trans ?_ hBound
    unfold completePruningAttachmentGram completePruningOrbitSup
    refine le_iSup_of_le r' (le_iSup_of_le o' (le_iSup_of_le ⟨f, ho'⟩ ?_))
    rw [ite_eq_left ⟨hr, hp', hlen⟩]
  · intro hBound
    unfold completePruningAttachmentGram completePruningOrbitSup
    apply iSup_le
    intro r'
    apply iSup_le
    intro o'
    apply iSup_le
    intro f
    split
    next h =>
      obtain ⟨hr, hPlan, hlen⟩ := h
      have hspec (e : Fin r') : (T.cut o').IsSide e (orbitPlanarSides (T.cut o') e) ∧
          (T.cut o').SideGenus (orbitPlanarSides (T.cut o') e) 0 := by
        obtain ⟨S, U, hs, hgU, _⟩ := hPlan e
        exact orbitPlanarSides_isSide _ _ ⟨U, hs, hgU⟩
      choose p hp hY using fun j => exists_original_component_native_image A T AC o' X
        f.val f.property l (Cuts.cut o' X f.val f.property) j
      change pruningAttachmentGramValue T o' b τ (fun j => H.length (f.val j)) ≤ bound
      rw [pruningAttachmentGramValue_eq_nativeCutAttachmentGram T A AC Cuts o' X f.val f.property
        l hg p hp hY _ (fun e => (hspec e).1) (fun e => (hspec e).2)
        b τ hsmall (fun e => by linarith [H.length_pos (f.val e), hlen e])]
      exact hBound r' o' f.val f.property hr hPlan hlen p hp hY
    next _ => exact zero_le

set_option maxHeartbeats 2200000 in
-- The complete family gives both the exact rank and the correct marked physical layout.
/-- On the physical non-nesting and central-mass event the actual Gram
norm of a complete marked layout is bounded by the Borel Q.7 supremum. -/
theorem originalAttachmentGramNorm_le_completePruningAttachmentGram
    (hg : 1 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin r → Finset (Fin (T.cut o).components)) (b τ δ : ℝ)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hδ : δ ≤ b / 4)
    (hside : ∀ e, (T.cut o).IsSide e (U e))
    (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hComplete : ∀ γ, γ ∈ pruningWaists (H := H) X δ ↔ γ ∈ Set.range κ) :
    let K := actualTrimmedAmbient l.group F b
    let E := retainedSourceEdges A T AC o X κ l p U K b τ
    let m := fun v => (nativeMaskedMeasure A T AC o X κ l p b v).real univ
    let c := fun e => conductance (H.length (κ e)) (physicalTrimmingRadius (H.length (κ e)) b)
    (∀ e ∈ E, ∀ f ∈ E, ¬ U e ⊂ U f) →
    (OrbitSurface.area l.group K).toReal / 2 ≤ nativeRetainedRootMass A T AC o X κ l p U b τ →
    ENNReal.ofReal (originalAttachmentGramNorm (T.cut o) U E
      (componentIndex (T.cut o) U E) m c) ≤ completePruningAttachmentGram T δ b τ X := by
  classical
  dsimp only
  intro hNest hCenter
  have hImage : Finset.univ.image κ = pruningWaists (H := H) X δ := by
    ext γ
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using (hComplete γ).symm
  have hRank : (pruningWaists (H := H) X δ).card = r := by
    rw [← hImage, Finset.card_image_of_injective _ (T.orbit_injective o X κ ho),
      Finset.card_univ, Fintype.card_fin]
  have hlen (e : Fin r) : H.length (κ e) ≤ δ :=
    (mem_pruningWaists.mp ((hComplete (κ e)).mpr (Set.mem_range_self e))).1
  have hPlan (e : Fin r) : ∃ S, (T.cut o).PlanarSide e S :=
    ⟨_, U e, hside e, hgen e, rfl⟩
  have hBound := ((completePruningAttachmentGram_le_iff_native T A AC Cuts X l
    hg δ b τ hsmall hδ (completePruningAttachmentGram T δ b τ X)).mp le_rfl)
      r o κ ho hRank hPlan hlen p hp hY
  rw [orbitPlanarSides_eq_of_planar T hg o U hside hgen] at hBound
  unfold nativeCutAttachmentGram at hBound
  dsimp only at hBound
  rw [ite_eq_left ⟨hNest, hCenter⟩] at hBound
  exact hBound

end Native

end WP.V5.Stage1.PruningAttachment
