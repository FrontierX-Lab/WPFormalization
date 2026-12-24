import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierShape
import Papers.WP.Proof.Spectral.Huang.RecordSource.ClosedGenusTwoCarrierCuts
import Papers.WP.Proof.Local.ActualOrbitalVolumeProduct.Definitions
import Papers.WP.Proof.Spectral.Huang.PantsDirac.PantsCoordinateSingleton

/-! Exact support of the original genus-two carrier statistic. The
remaining WP gluing obligation is confined to these physical shapes. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.WindowRecords
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Critical.CutGraphData WP.Geometry.HyperbolicCusps
open WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.StarOrbitalCut
open WP.V5.Local.BorderedSource
open scoped UpperHalfPlane ENNReal BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (Top : MulticurveTopology.{u, v, w, z} G H) {r : ℕ}

/-- If the actual orbit supplies a selected physical root in genus two,
there are only three possible length-box dimensions and the formal side
assignment normalization on each is exactly one half. -/
theorem closed_genus_two_original_carrier_slot_count_and_coefficient
    (o : Top.Orbit 2 0 r) (h a k : ℕ)
    (c : Fin (Top.cut o).components)
    (hIncident : ∀ e : Fin r, ∃ j : Fin 2, (Top.cut o).edgeVertex (e,j) = c)
    (hType : carrierTypeMatch (Top.cut o) c h a k) :
    Top.coefficient o = (1 : ℝ≥0∞)/2 ∧ a = 0 ∧
      ((r = 1 ∧ h = 1 ∧ k = 1) ∨ (r = 2 ∧ h = 0 ∧ k = 3) ∨ (r = 3 ∧ h = 0 ∧ k = 3)) := by
  let D := Top.cut o
  obtain ⟨hExt,hGenus,hCusp,hDegree⟩ := hType
  obtain ⟨hIndex,hCases⟩ := closed_genus_two_rooted_carrier_cases D (Top.cut_stable o)
    (Top.cut_euler o) hExt (Top.cut_connected o) c hIncident
  have hCuspZero : cuspCount D c = 0 := by
    unfold cuspCount
    let _ : IsEmpty {i : Fin 0 // D.cuspVertex i = c} := ⟨fun i => i.val.elim0⟩
    exact Fintype.card_eq_zero
  have hAz : a = 0 := hCusp.symm.trans hCuspZero
  have hk : D.boundaryCount c = k := by
    rw [boundaryCount_eq,hCuspZero,zero_add]
    exact hDegree
  have hTopo := (closed_genus_two_proper_carrier_cut D (Top.cut_stable o)
    (Top.cut_euler o) hExt).2.2.2 c
  have hkPants (hc : D.genus c = 0) : k = 3 := by
    rcases hTopo with hP | hT
    · exact hk.symm.trans hP.2
    · exact (Nat.zero_ne_one (hc.symm.trans hT.1)).elim
  have hkTorus (hc : D.genus c = 1) : k = 1 := by
    rcases hTopo with hP | hT
    · exact (Nat.zero_ne_one (hP.1.symm.trans hc)).elim
    · exact hk.symm.trans hT.2
  refine ⟨?_,hAz,?_⟩
  · unfold MulticurveTopology.coefficient
    rw [hIndex]
    norm_num [one_div]
  · rcases hCases with ⟨hr,hEach,_⟩ | ⟨hr,hGc,_,_⟩ | ⟨hr,hEach,_⟩
    · exact Or.inl ⟨hr,hGenus.symm.trans (hEach c),hkTorus (hEach c)⟩
    · exact Or.inr (Or.inl ⟨hr,hGenus.symm.trans hGc,hkPants hGc⟩)
    · exact Or.inr (Or.inr ⟨hr,hGenus.symm.trans (hEach c),hkPants (hEach c)⟩)

variable (A : AmbientRealization H) (hcA : CompleteAmbient A)
  (beta : ∀ X : G.Moduli 2 0 (fun _ => 0), Fin 0 ≃
    ParabolicCuspClass (chosenSourceLift (A.model 2 0 X).surface).group)

/-- The exceptional shapes outside the three physical support cases
contribute zero before integration, at every original WP sample. -/
theorem closed_genus_two_original_carrier_zero_off_support
    (o : Top.Orbit 2 0 r) (W : ℝ) (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hOff : ¬ (a = 0 ∧ ((r = 1 ∧ h = 1 ∧ k = 1) ∨
           (r = 2 ∧ h = 0 ∧ k = 3) ∨ (r = 3 ∧ h = 0 ∧ k = 3)))) :
    actualTypedStarShape A hcA beta (Top.cut o) W h a k f T = fun _ => 0 := by
  classical
  funext X
  unfold actualTypedStarShape
  dsimp only
  refine (tsum_congr (g := fun _ => (0 : ℝ≥0∞)) ?_).trans (by simp only [tsum_zero])
  intro s
  split_ifs with hIso
  · obtain ⟨I⟩ := hIso
    apply Finset.sum_eq_zero
    intro c hC
    obtain ⟨hHit,hType⟩ := (Finset.mem_filter.mp hC).2
    have hHit' (e : Fin r) : ∃ j : Fin 2, (Top.cut o).edgeVertex (e,j) = I.vertexEquiv c := by
      obtain ⟨j,hj⟩ := hHit e
      exact ⟨if I.flip e then j.rev else j,(I.edge_eq e j).symm.trans (congrArg I.vertexEquiv hj)⟩
    exact (hOff (closed_genus_two_original_carrier_slot_count_and_coefficient Top o h a k
      (I.vertexEquiv c) hHit' ((carrierTypeMatch_iso I c h a k).mp hType)).2).elim
  · rfl

open scoped _root_.Classical in
/-- Both sides of the original shape integration formula vanish off the
three actual closed genus-two carrier types. The integral keeps the
original cutoff, orientation factor and edge Jacobian. -/
theorem closed_genus_two_typed_shape_wp_lintegral_off_support
    (o : Top.Orbit 2 0 r) (M : HuangBorderedModuliFamily.{u, v, w} G) (W : ℝ)
    (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (hOff : ¬ (a = 0 ∧ ((r = 1 ∧ h = 1 ∧ k = 1) ∨
           (r = 2 ∧ h = 0 ∧ k = 3) ∨ (r = 3 ∧ h = 0 ∧ k = 3)))) :
    Measurable (actualTypedStarShape A hcA beta (Top.cut o) W h a k f T) ∧
    (∫⁻ X, actualTypedStarShape A hcA beta (Top.cut o) W h a k f T X
      ∂G.wpMeasure 2 0 (fun _ => 0)) =
      ((Top.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ W},
          (∑ c ∈ Finset.univ.filter (fun c =>
            (∀ e : Fin r, ∃ b : Fin 2, (Top.cut o).edgeVertex (e,b) = c) ∧
              carrierTypeMatch (Top.cut o) c h a k),
            ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
              rootAverage M (Top.cut o) (Top.cut_stable o) c x f T)) *
              ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  classical
  have hNone : Finset.univ.filter (fun c =>
      (∀ e : Fin r, ∃ b : Fin 2, (Top.cut o).edgeVertex (e,b) = c) ∧
        carrierTypeMatch (Top.cut o) c h a k) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro c _ hc
    exact hOff (closed_genus_two_original_carrier_slot_count_and_coefficient
      Top o h a k c hc.1 hc.2).2
  rw [closed_genus_two_original_carrier_zero_off_support Top A hcA beta o W h a k f T hOff]
  exact ⟨measurable_const, by
    simp only [hNone, Finset.sum_empty, zero_mul, lintegral_zero, mul_zero]⟩

private theorem source_pants_moduli_unique {SB : SourceBundle A hcA}
    {W₀ : ClassicalWPSource SB} (Slices : ClassicalBorderedSlices W₀)
    {g n : ℕ} (hg : g = 0) (hn : n = 3) (hs : WP.Stable g n)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) (Y Z : G.Moduli g n L) : Y = Z := by
  subst g n
  exact (WP.V5.Spectral.PantsDiracProof.pants_original_subsingleton
    (Slices.typeSource 0 3 hs) L hL).elim Y Z

open scoped _root_.Classical in
/-- For the two closed genus-two cut types with a selected pants carrier,
the actual cut-moduli readout depends only on the physical lengths. -/
theorem closed_genus_two_pants_shape_depends_only_on_lengths
    {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
    (o : Top.Orbit 2 0 r)
    (F : ∀ c : Fin (Top.cut o).components,
      (ℝ → ℝ) → ℝ → PieceTotal W₀ (Top.cut o) (Top.cut_stable o) c → ℝ)
    (f : ℝ → ℝ) (T : ℝ) (x : PositiveLengths r)
    (Y Z : PieceTuple (G := G) (Top.cut o) x.val) :
    starCutOrbitalSumSelected W₀ Slices (Top.cut o) (Top.cut_stable o)
        (fun c => carrierTypeMatch (Top.cut o) c 0 0 3) F f T ⟨x,Y⟩ =
      starCutOrbitalSumSelected W₀ Slices (Top.cut o) (Top.cut_stable o)
        (fun c => carrierTypeMatch (Top.cut o) c 0 0 3) F f T ⟨x,Z⟩ := by
  classical
  unfold starCutOrbitalSumSelected
  apply Finset.sum_congr rfl
  intro c hc
  have hCarrier := (Finset.mem_filter.mp hc).2.2
  have hg : (Top.cut o).genus c = 0 := hCarrier.2.1
  have hn : (Top.cut o).boundaryCount c = 3 := by
    rw [boundaryCount_eq, hCarrier.2.2.1, zero_add]
    exact hCarrier.2.2.2
  have hSame := source_pants_moduli_unique A hcA Slices hg hn (Top.cut_stable o c)
    ((Top.cut o).boundaryLengths x.val c)
    (cutLengthFace (Top.cut o) x c).nonnegative (Y c) (Z c)
  unfold cutModuliToTotal
  dsimp only
  rw [hSame]

end WP.V5.Spectral.TypedCarrier
