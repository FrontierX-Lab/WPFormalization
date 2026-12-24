import Papers.WP.Proof.Spectral.FixedEnergy.PantsIsolationLowerCount
import Papers.WP.Proof.Spectral.FixedEnergy.PantsIsolationSharpSpectrum
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCrossingDeletion
import Papers.WP.Proof.Spectral.FixedEnergy.PrefixMean
import Papers.WP.Proof.Spectral.CriticalMatching.ActualSourceNoncompact.SourceCusps

/-! The buffered deterministic comparison in the exhaustion proof of (V.4). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.ActualSourceNoncompact WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral WP.V5.Spectral.FunnelEnergyProof
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal

private theorem buffered_pants_prefix_le_spectrum_of_cut_count
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (hGraph : SourceGraphCertificates W) (T : MulticurveTopology.{u,v,w,z} G H)
    (a t : ActualOperator.LowEnergy) (S d : ℝ)
    (hPrefix : ∀ l : ℝ, 0 ≤ l → (modelEnergy l ≤ a.val ↔ l ≤ S))
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (hs : WP.Stable g n) (hg : 1 ≤ g)
    (Del : ℝ≥0∞) (hD : Del ≠ ⊤)
    (hLower : ∀ (k : ℕ) (κ : Fin k → H.Primitive g n X) (o : T.Orbit g n k),
      T.orbitMem o X κ →
        ∀ (leaf : Fin k → Fin (T.cut o).components), (∀ i, PantsLeafData (T.cut o) i (leaf i)) →
          (∀ i, H.length (κ i) ∈ Icc d S) →
          (k : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure (sourceLift W g n hs X).group
            (hGraph g n hs X) (Iic t) + 1 + Del) :
    (pantsEnergyCount H X a.val : ℝ) ≤ actualPositiveEnergyPrefixCount W hGraph X t +
      (H.pantsCount X d : ℝ) + (Nat.card (IntersectingPantsPair T X S) : ℝ) + Del.toReal + 1 := by
  classical
  let catalog := H.shortPlanar X 2 S
  let eligible := catalog.filter (fun γ => d ≤ H.length γ)
  let small := catalog.filter (fun γ => ¬ d ≤ H.length γ)
  have heSub : eligible ⊆ catalog := Finset.filter_subset _ _
  have hsmall : small ⊆ H.shortPlanar X 2 d := by
    intro γ hγ
    obtain ⟨hγ,hshort⟩ := Finset.mem_filter.mp hγ
    obtain ⟨_,U,hU,hUc⟩ := (H.mem_shortPlanar X 2 S γ).mp hγ
    exact (H.mem_shortPlanar X 2 d γ).mpr ⟨(lt_of_not_ge hshort).le,U,hU,hUc⟩
  have hCounts : pantsEnergyCount H X a.val ≤ eligible.card + H.pantsCount X d := by
    rw [pantsEnergyCount_eq_prefix H X a.val S hPrefix]
    have hSplit : catalog.card = eligible.card + small.card := by
      have h := Finset.card_sdiff_add_card_inter catalog eligible
      have hDiff : catalog \ eligible = small := by
        ext γ
        simp only [eligible,small,Finset.mem_sdiff,Finset.mem_filter]
        tauto
      have hInter : catalog ∩ eligible = eligible := Finset.inter_eq_right.mpr heSub
      rw [hDiff,hInter,add_comm] at h
      exact h.symm
    change H.planarCount X 2 S ≤ eligible.card + H.planarCount X 2 d
    rw [H.planarCount_eq_card,H.planarCount_eq_card]
    exact hSplit.le.trans (Nat.add_le_add_left (Finset.card_le_card hsmall) eligible.card)
  obtain ⟨k,κ,o,hκ,hKept,hLeaf,hOverlap⟩ := crossing_trimmed_pants_orbit T X S hg eligible heSub
  choose leaf hleaf using hLeaf
  have hwaist (i : Fin k) : H.length (κ i) ∈ Icc d S := by
    have hi := Finset.mem_sdiff.mp ((hKept (κ i)).mpr ⟨i,rfl⟩)
    obtain ⟨hcatalog,hpos⟩ := Finset.mem_filter.mp hi.1
    exact ⟨hpos,((H.mem_shortPlanar X 2 S (κ i)).mp hcatalog).1⟩
  let l := sourceLift W g n hs X
  let μ := ActualOperator.lowEnergyMeasure l.group (hGraph g n hs X) (Iic t)
  have h : (k : ℝ≥0∞) ≤ μ + 1 + Del := hLower k κ o hκ leaf hleaf hwaist
  have hμ : μ ≠ ⊤ := by
    change ActualOperator.lowEnergyMeasure l.group (hGraph g n hs X) {e | e.val ≤ t.val} ≠ ⊤
    rw [actualLowMeasure_window_eq_finrank]
    exact ENNReal.natCast_ne_top _
  have hcount : (k : ℝ) ≤ μ.toReal + 1 + Del.toReal := by
    have h' := (ENNReal.toReal_le_toReal (ENNReal.natCast_ne_top _)
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hμ,ENNReal.one_ne_top⟩,hD⟩)).mpr h
    simpa only [ENNReal.toReal_add hμ ENNReal.one_ne_top,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hμ,ENNReal.one_ne_top⟩) hD,
      ENNReal.toReal_natCast,ENNReal.toReal_one] using h'
  have hE1 : (pantsEnergyCount H X a.val : ℝ) ≤ (eligible.card : ℝ) + (H.pantsCount X d : ℝ) :=
    by exact_mod_cast hCounts
  have hE2 : (eligible.card : ℝ) ≤ (k : ℝ) + (Nat.card (IntersectingPantsPair T X S) : ℝ) :=
    by exact_mod_cast hOverlap
  rw [actualPositiveEnergyPrefixCount, dite_eq_left hs]
  change _ ≤ μ.toReal + _ + _ + Del.toReal + 1
  linarith

/-- The buffered physical pants prefix is bounded by the actual spectral
prefix, the small-waist count, the two explicit deletion budgets, and
one global constant. All counts are on the same WP surface. -/
theorem actual_buffered_pants_prefix_le_spectrum
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (S₀ : ClassicalBorderedSlices W)
    (hGraph : SourceGraphCertificates W)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (a t : ActualOperator.LowEnergy) (ha : 0 < a.val) (hat : a < t) :
    ∃ S : ℝ, 0 < S ∧ ∀ d : ℝ, 0 < d →
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
      1 ≤ n → Nat.ceil (2 * L / Real.pi) + 3 ≤ g →
      ∀ (β : ∀ Y : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g n Y).surface).group),
      (pantsEnergyCount H X a.val : ℝ) ≤ actualPositiveEnergyPrefixCount W hGraph X t +
        (H.pantsCount X d : ℝ) + (Nat.card (IntersectingPantsPair T X S) : ℝ) +
        (pantsCollisionDeletionMajorant A.ambient T AC X β L).toReal + 1 := by
  have ht : 0 < t.val := ha.trans hat
  obtain ⟨S,hS,_hES,hPrefix⟩ := modelEnergy_prefix_cutoff a.val ha a.property.2
  refine ⟨S,hS,?_⟩
  intro d hd
  let η := t.val - a.val
  have hη : 0 < η := sub_pos.mpr hat
  obtain ⟨L,hL,hLower⟩ := original_pants_lower_count_after_collision_deletion A.ambient T AC Cuts S₀ F₀ stable03
    R₀ P₀ pants₀ d S t.val η hd ht t.property.2 hη
  refine ⟨L,hL,?_⟩
  intro g n X hn hg β
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  apply buffered_pants_prefix_le_spectrum_of_cut_count W hGraph T a t S d hPrefix X hs (by omega)
    (pantsCollisionDeletionMajorant A.ambient T AC X β L)
    (pantsCollisionDeletionMajorant_ne_top A.ambient T AC X β L)
  intro k κ o hκ leaf hleaf hwaist
  have hEnergy (i : Fin k) : modelEnergy (H.length (κ i)) ≤ t.val - η := by
    have hi := (hPrefix _ (H.length_pos _).le).mpr (hwaist i).2
    dsimp [η]
    linarith
  let l := sourceLift W g n hs X
  exact hLower g n k o X κ hκ (B.regularity g n hs X) l β leaf hleaf hwaist (hGraph g n hs X)
    (actual_source_cusp_not_compact W g n hs X (by omega)) hEnergy hg

/-- The physical spectral lower comparison with the original collar cutoff
4S+8R+1, on the same surface as the eigenvalue and pants counts. -/
theorem actual_buffered_pants_prefix_le_spectrum_sharp
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    {A : HuangCarrierGeometry G H} {B : SourceBundle A.ambient A.complete_domain}
    (W : ClassicalWPSource B) (S₀ : ClassicalBorderedSlices W)
    (hGraph : SourceGraphCertificates W)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (RG : MulticurveRestrictionGeometry G H T)
    (a t : ActualOperator.LowEnergy) (ha : 0 < a.val) (hat : a < t) :
    ∃ S : ℝ, 0 < S ∧ ∀ d : ℝ, 0 < d →
    ∃ R : ℝ, 0 < R ∧ ∀ (g n : ℕ) (X : G.Moduli g n (fun _ => 0)),
      1 ≤ n → 4 ≤ g →
      ∀ (β : ∀ Y : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.ambient.model g n Y).surface).group),
      (pantsEnergyCount H X a.val : ℝ) ≤ actualPositiveEnergyPrefixCount W hGraph X t +
        (H.pantsCount X d : ℝ) + (Nat.card (IntersectingPantsPair T X S) : ℝ) +
        (sharpPantsCollisionDeletionMajorant A.ambient T AC β X S R).toReal + 1 := by
  have ht : 0 < t.val := ha.trans hat
  obtain ⟨S,hS,_hES,hPrefix⟩ := modelEnergy_prefix_cutoff a.val ha a.property.2
  refine ⟨S,hS,?_⟩
  intro d hd
  let η := t.val - a.val
  have hη : 0 < η := sub_pos.mpr hat
  obtain ⟨R,hR,hLower⟩ := original_pants_lower_count_after_sharp_collision_deletion A.ambient T AC Cuts
    S₀ F₀ stable03 RG d S t.val η hd hS.le ht t.property.2 hη
  refine ⟨R,hR,?_⟩
  intro g n X hn hg β
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  apply buffered_pants_prefix_le_spectrum_of_cut_count W hGraph T a t S d hPrefix X hs (by omega)
    (sharpPantsCollisionDeletionMajorant A.ambient T AC β X S R)
    (sharp_pants_collision_deletion_majorant_ne_top A.ambient T AC β X S R)
  intro k κ o hκ leaf hleaf hwaist
  have hEnergy (i : Fin k) : modelEnergy (H.length (κ i)) ≤ t.val - η := by
    have hi := (hPrefix _ (H.length_pos _).le).mpr (hwaist i).2
    dsimp [η]
    linarith
  let l := sourceLift W g n hs X
  exact hLower g n k o X κ hκ (B.regularity g n hs X) l β leaf hleaf hwaist (hGraph g n hs X)
    (actual_source_cusp_not_compact W g n hs X (by omega)) hEnergy hg

end WP.V5.Stage1.FixedEnergy
