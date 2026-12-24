import Papers.WP.Proof.Spectral.Cusps.ActualShortPantsResidualLowerCount
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.PantsDictionary
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsEnds.LiftedPantsRecognition
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.TuplePartition

/-! The entire original unoriented short-pants catalogue yields a
single actual geodesic cut on the same WP source, in every stable genus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option warningAsError true

universe u v w z

open Set MeasureTheory Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.HTMoments WP.V5.Stage1.NativePantsEnds WP.V5.Task2.ShortCurves
open WP.RandomGeometry WP.Critical WP.V5.Task2.CriticalMoving PartialSpectral

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  (T : MulticurveTopology.{u, v, w, z} G H)

/-- For positive genus, the planar-side convention in the growing
genus concentration counts exactly the original one-edge pants. -/
theorem original_planar_pants_count_eq_positive_genus
    {g n : ℕ} (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    planarCuspCount T X 2 L = H.pantsCount X L := by
  have hs (γ : H.Primitive g n X) : hasPlanarCuspSide T γ 2 ↔
      ∃ S : Finset (Fin n), H.planarSide γ = some S ∧ S.card = 2 := by
    constructor
    · rintro ⟨o,ho,S,hS,hC⟩
      exact ⟨S,(T.planarSide_iff o X (fun _ => γ) ho hg 0 S).mpr hS,hC⟩
    · rintro ⟨S,hS,hC⟩
      have hSimple := H.planar_simple γ S hS
      obtain ⟨o,ho,_⟩ := T.orbit_partition X (fun _ : Fin 1 => γ)
        (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hSimple)
        (fun i j h => (h (Subsingleton.elim i j)).elim)
      exact ⟨o,ho,S,(T.planarSide_iff o X (fun _ => γ) ho hg 0 S).mp hS,hC⟩
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun γ => (and_comm.trans (and_congr_right (fun _ => hs γ))))

variable (RG : MulticurveRestrictionGeometry G H T) (C : CollarGeometry G H T)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)

include RG C AC Cuts in
/-- The entire original unoriented pants catalogue supplies pairwise
disjoint actual type-(0,2,1) components of one cut of the same surface. -/
theorem original_short_pants_actual_cut_family
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (L : ℝ) (hCollar : L < 2 * Real.arsinh 1) :
    let B := A.model g n X
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    let hf := source_lift_finite_area B.surface (AC.complete_domain g n X) l
    let k := planarCuspCount T X 2 L
    ∃ (F : Finset (Classes.Primitive l.group))
      (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘
        (Classes.representative l.group c).axis) (Ico 0 (Classes.length l.group c)))
      (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
      (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen l.group F),
      (∀ c ∈ F, Classes.length l.group c ≤ L) ∧
      (∀ i, let Q := OriginalBD.borderedGeometry l.group F (z i) (hz i) hf hs hd
        Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1) ∧
      Pairwise (Disjoint on fun i => ambientComponentImage l.group F (z i)) := by
  classical
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  let K := originalShortPants T X L
  let k := K.card
  let b : Fin k ≃ {c : H.Primitive g n X // c ∈ K} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let κ (i : Fin k) := (b i).val
  have hinj : Function.Injective κ := fun _ _ h => b.injective (Subtype.ext h)
  have hK (i : Fin k) := (mem_originalShortPants T X L (κ i)).mp ((b i).property)
  obtain ⟨o,ho,leaf,hleaf⟩ := original_tuple_cut_leaves T RG C X κ hinj
    (fun i => (hK i).2) L hCollar (fun i => (hK i).1)
  let F₀ := physicalCut A X κ
  let HS₀ := physicalCut_simple A T AC o X κ ho
  let HD₀ := physicalCut_disjoint A T AC o X κ ho
  let F := cutClasses B.surface hc B.curves l F₀
  let HS := mappedFiniteCut_simple B.surface hc B.curves l F₀ HS₀
  let HD := mappedFiniteCut_disjoint B.surface hc B.curves l F₀ HD₀
  let hf := source_lift_finite_area B.surface hc l
  have hF : ∀ a ∈ F, Classes.length l.group a ≤ L := by
    intro a ha
    obtain ⟨x,hx,heq'⟩ := Finset.mem_map.mp ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [← heq']
    exact (primitiveEquiv_length B.surface hc B.curves l _).trans_le
      ((A.length_eq g n X (κ i)).trans_le (hK i).1)
  choose z hz hY hCompletion using
    fun i => exists_original_component_native_completion A T AC Cuts o X κ ho l (leaf i)
  let R := Cuts.cut o X κ ho
  have hType (i : Fin k) :
      let Q := OriginalBD.borderedGeometry l.group F (z i) (hz i) hf HS HD
      Q.genus = 0 ∧ Q.cusps = 2 ∧ Q.boundaries = 1 := by
    obtain ⟨ci⟩ := hCompletion i
    obtain ⟨hp,_,_,hb,ha⟩ :=
      native_pants_whole_dictionary A T AC Cuts o X κ ho l i (leaf i) (hleaf i)
        (z i) (hz i) (hY i) ci
    obtain ⟨hg,hn⟩ := native_zero_two_of_lifted_pants l.group F (z i) (hz i) hf HS HD hp hb ha
    exact ⟨hg,hn,hb⟩
  have hDis : Pairwise (Disjoint on fun i => ambientComponentImage l.group F (z i)) := by
    intro i j hij
    change Disjoint (ambientComponentImage l.group F (z i)) (ambientComponentImage l.group F (z j))
    rw [Set.disjoint_left]
    intro p hpi hpj
    let Q := sourceIsometry B.surface hc l
    have hi : Q p ∈ (R.piece (leaf i)).point '' intrinsicInterior (R.piece (leaf i)).model := by
      rw [← hY i]
      exact ⟨p,hpi,rfl⟩
    have hj : Q p ∈ (R.piece (leaf j)).point '' intrinsicInterior (R.piece (leaf j)).model := by
      rw [← hY j]
      exact ⟨p,hpj,rfl⟩
    rw [R.image_eq] at hi hj
    obtain ⟨hpi,hi⟩ := hi
    obtain ⟨hpj,hj⟩ := hj
    have hLeaf : leaf i = leaf j := hi.symm.trans hj
    exact (pantsLeaf_injective (T.cut o) leaf hleaf).ne hij hLeaf
  rw [original_planarCuspCount_card T]
  exact ⟨F,HS,HD,z,hz,hF,hType,hDis⟩

include RG C AC Cuts in
/-- Apply the actual Lemma 14.6 to every counted original waist, including
the genus-zero one-edge convention. The count and the spectral quotient
refer to the same original source. -/
theorem original_short_pants_count_le_actual_residual
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
    (hCollar : residualLengthThreshold e < 2 * Real.arsinh 1) :
    let B := A.model g n X
    let := source_lift_discrete B.surface l
    let := source_lift_free B.surface l
    ∀ (D : Cusps.CuspAtlas l.group)
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group)),
      (∀ lam ∈ Ioo (0 : ℝ) (1/4),
        eigenspace (ActualOperator.laplacian l.group hG) lam =
          Cusps.cuspidalEigenspace D hG lam ⊔ Cusps.residualEigenspace D hG lam) →
      ((planarCuspCount T X 2 (residualLengthThreshold e) - 1 : ℕ) : ℝ≥0∞) ≤
        residualPantsCount l.group D hG e := by
  dsimp only
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  intro D hG hSplit
  obtain ⟨F,hs,hd,z,hz,hLen,hType,hDis⟩ :=
    original_short_pants_actual_cut_family T RG C AC Cuts X l
      (residualLengthThreshold e) hCollar
  exact actual_short_pants_residual_count_ge_of_type l.group
    (source_lift_finite_area B.surface hc l) F hs hd z hz e he heq
    hLen hType hDis D hG hSplit

end WP.V5.Spectral.ShortPantsResidual
