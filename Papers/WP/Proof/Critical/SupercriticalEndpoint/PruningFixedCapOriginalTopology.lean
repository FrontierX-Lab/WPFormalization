import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalCuff
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningNativeSyncEvents

/-! On the verified original short-cap event, area identifies the
same physical small chamber and its prescribed original WP type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison
open WP.V5.Stage1.LogCuspBudget
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory RegionCompletion
open WP.Geometry.HyperbolicCusps

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "D" => T.cut o
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance nativeCapTopoDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance nativeCapTopoFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_pruning_cap_topology_of_small_waist_agreement
    (hg : 1 ≤ g) (β : Fin n ≃ ParabolicCuspClass (l).group) (δ : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X β δ)
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen (l).group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (hδ : H.length (κ i) ≤ δ)
    (U : Finset (Fin (D).components)) (hU : (D).IsSide i U) (hGen : (D).SideGenus U 0)
    (hSmall : 2 * ((D).cuspSet U).card < 2*g+n)
    (z : ℍ) (hz : z ∈ cutOpen (l).group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection (l).group ∘ (Classes.representative (l).group c).axis)
      (Ico 0 (Classes.length (l).group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace (l).group c) (Classes.trace (l).group d))
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i) :
    let Q := OriginalBD.borderedGeometry (l).group (E i) z hz hf hs hd
    Q.cusps = ((D).cuspSet U).card ∧ Q.boundaries = 1 ∧
      OriginalBD.geometricGenus (l).group (E i) z hz hf hs hd = 0 := by
  intro Q
  obtain ⟨S₀,S₁,hγ,hOld,hSame,hNative,_⟩ := hAgree (κ i) hδ
  let σ := ambientSingletonWaistWindow A T AC X (κ i) hγ δ hδ
  let d := nativeTuple B hc l σ
  let di := nativeTuple_injective B hc l σ
  let ds := nativeTuple_simple B hc l σ
  let dd := nativeTuple_disjoint B hc l σ
  let J := MarkedCut.cutData (l).group d di ds dd hf β
  let a := MarkedCut.componentEquiv (l).group d di ds dd hf β
  let F₀ := MarkedCut.orderedCut (l).group d
  let P₀ := MarkedCut.pieceAt (l).group d di ds dd hf β
  let k := ((D).cuspSet U).card
  have hL : H.planarSide (κ i) = some ((D).cuspSet U) :=
    (T.planarSide_iff o X κ ho hg i _).mpr ⟨U,hU,hGen,rfl⟩
  have hk : S₁.card = k := hSame.symm.trans
    (congrArg Finset.card (Option.some.inj (hOld.symm.trans hL)))
  change J.PlanarSide 0 S₁ at hNative
  obtain ⟨U₁,hU₁,hG₁,hLab⟩ := hNative
  have hConn := MarkedCut.cut_connected (l).group d di ds dd hf β
  have hCard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U₁)
  have hIn := Finset.card_pos.mpr hU₁.1
  have hOut := Finset.card_pos.mpr hU₁.2.1
  have hMax := OneEdgeCut.components_le_two J hConn
  rw [Finset.card_univ,Fintype.card_fin] at hCard
  obtain ⟨c₁,hU₁eq⟩ := Finset.card_eq_one.mp (show U₁.card = 1 by omega)
  have hF : F₀ = (E i) := by
    ext c
    simp [F₀,d,σ,MarkedCut.orderedCut,nativeTuple,ambientSingletonWaistWindow,physicalCut,cutClasses]
  have hz₀ : z ∈ cutOpen (l).group F₀ := hF.symm ▸ hz
  let v₀ : Components (l).group F₀ :=
    ConnectedComponents.mk (⟨OrbitSurface.projection (l).group z,hz₀⟩ : complement (l).group F₀)
  let v₁ := a.symm c₁
  let Ω (v : Components (l).group F₀) := componentImage (l).group F₀ v
  have hΩ₀ : Ω v₀ = ambientComponentImage (l).group (E i) z :=
    (componentImage_eq_ambient_of_root (l).group F₀ v₀ z hz₀ rfl).trans
      (congrArg (fun F' => ambientComponentImage (l).group F' z) hF)
  let μ := OrbitSurface.area (l).group
  have hZero := original_native_cap_full_area A T AC Cuts o X κ ho l p hp hY i U hU hGen z hz hOpen
  have hA₀ : (μ (Ω v₀)).toReal = 2*Real.pi*((k:ℝ)-1) := by
    rw [hΩ₀,canonical_area_interior (l).group (E i) z hz]
    exact hZero
  have hMat := planar_side_euler_cost J 0 U₁ hU₁ hG₁
  rw [hLab,hU₁eq,hk] at hMat
  simp only [Finset.sum_singleton,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hMat
  have hA₁ : (μ (Ω v₁)).toReal = 2*Real.pi*((k:ℝ)-1) := by
    rw [←Measure.real_def,MarkedCut.native_cut_component_area_real (l).group d di ds dd hf β c₁,hMat]
  have hSameRoot : v₀ = v₁ := by
    by_contra hne
    have hDis : Disjoint (Ω v₀) (Ω v₁) := componentImages_disjoint (l).group F₀ hne
    have hPair : ({a v₀,c₁} : Finset (Fin J.components)) = Finset.univ := by
      have hn : a v₀ ≠ c₁ := fun h => hne (a.eq_symm_apply.mpr h)
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ,Fintype.card_fin,Finset.card_pair hn]
      exact hMax
    have hCover : Ω v₀ ∪ Ω v₁ = complement (l).group F₀ := by
      rw [← componentImages_cover (l).group F₀]
      ext x
      simp only [mem_union,mem_iUnion]
      refine ⟨fun h => h.elim (fun h₀ => ⟨v₀,h₀⟩) (fun h₁ => ⟨v₁,h₁⟩),?_⟩
      rintro ⟨w,hw⟩
      have hw' : a w ∈ ({a v₀,c₁} : Finset (Fin J.components)) := hPair.symm ▸ Finset.mem_univ _
      rcases Finset.mem_insert.mp hw' with he | he
      · exact Or.inl (a.injective he ▸ hw)
      · have he₁ : w = v₁ := a.eq_symm_apply.mpr (Finset.mem_singleton.mp he)
        exact Or.inr (by simpa only [he₁] using hw)
    have hArea : (μ (Ω v₀) + μ (Ω v₁)).toReal = (μ univ).toReal := by
      rw [← measure_union hDis (componentImage_open (l).group F₀ v₁).measurableSet,hCover]
      exact congrArg ENNReal.toReal (measure_of_measure_compl_eq_zero (by
        simpa only [complement, compl_compl] using MarkedCut.cutTrace_area_zero (l).group F₀))
    have hFin (v : Components (l).group F₀) : μ (Ω v) ≠ ⊤ :=
      ne_top_of_le_ne_top hf (measure_mono (subset_univ _))
    have hMeasure := (sourceIsometry_area (B).surface hc l).measure_preimage
      (s := univ) MeasurableSet.univ.nullMeasurableSet
    simp only [preimage_univ] at hMeasure
    change μ univ = (B).surface.area univ at hMeasure
    rw [ENNReal.toReal_add (hFin v₀) (hFin v₁),hA₀,hA₁,hMeasure,
      (B).gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at hArea
    have hE := (B).euler_eq
    rw [(A.topology g n X).1,(A.topology g n X).2,A.cusped g n X,add_zero] at hE
    have hInt : 2*k < (B).negativeEuler + 2 := by dsimp only [k]; omega
    have hR : (2:ℝ)*k < ((B).negativeEuler : ℝ)+2 := by exact_mod_cast hInt
    have hResult := mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
      (show 2*Real.pi * (2*((k:ℝ)-1)) = 2*Real.pi*((B).negativeEuler:ℝ) by
        calc
          _ = 2*Real.pi*((k:ℝ)-1) + 2*Real.pi*((k:ℝ)-1) := by ring
          _ = _ := hArea)
    linarith
  have hNativeCusp : (P₀ c₁).model.cusps = k := by
    have hC := Fintype.card_congr (MarkedCut.cuspEquiv (l).group d di ds dd hf β c₁)
    simp only [Fintype.card_fin,Fintype.card_subtype] at hC
    change (P₀ c₁).model.cusps = _ at hC
    have hEq : J.cuspSet {c₁} = S₁ := hU₁eq ▸ hLab
    rw [←hk,←hEq]
    simpa only [MulticurveCutData.cuspSet,Finset.mem_singleton] using hC
  have hCusp : Q.cusps = k := by
    have hC := piece_cusps_eq_of_sameImage (l).group F₀ (E i) hf
      (MarkedCut.orderedCut_simple (l).group d ds) (MarkedCut.orderedCut_disjoint (l).group d dd)
      hs hd v₁ z hz (hSameRoot ▸ hΩ₀)
    exact hC.symm.trans hNativeCusp
  have hOne := original_native_separating_waist_has_one_cuff A T AC Cuts o X κ ho l
    hg i U hU hGen z hz hs hd
  exact ⟨hCusp,hOne,original_native_cap_planar_from_cusp_and_cuff A T AC Cuts o X κ ho l
    p hp hY i U hU hGen z hz hs hd hOne hCusp hOpen⟩



open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Spectral
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.FermiCollar

/-- The original trimmed Q.7 cap bound on the proved short-cap type
event. The selected cap and its WP coordinates are both constructed. -/
theorem exists_original_trimmed_cap_majorant_on_type_event
    {hA : CompleteAmbient A} {SB : SourceBundle A hA} {W : ClassicalWPSource SB}
    {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)
    (hg : 1 ≤ g) (β : Fin n ≃ ParabolicCuspClass (l).group) (δ : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X β δ)
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen (l).group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGen : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (hSmall : 2 * ((D).cuspSet (U i)).card < 2*g+n)
    (b : ℝ) (hb : 0 ≤ b) (htrim : b ≤ (2 * Real.exp 1)⁻¹)
    (hδb : δ ≤ b/4) (hlen : ∀ j, H.length (κ j) ≤ δ) :
    let k := ((D).cuspSet (U i)).card
    let L := H.length (κ i)
    let K := actualTrimmedAmbient (l).group F b
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) K
    ∃ (hSt : Stable 0 (k+1)) (ρ : MarkedRepresentation
      (W.typeData 0 (k+1) hSt).referencePeripheral (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
      let x := nativeSourcePoint N.slices 0 k 1 hSt (fun _ => L) (fun _ => H.length_pos (κ i)) ρ
      (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
        (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
        nativeFixedCapAttachmentMajorant M k hSt L (H.length_pos (κ i)) δ x := by
  let f : Fin 1 → H.Primitive g n X := fun _ => κ i
  obtain ⟨oi,hoi,_⟩ := T.orbit_partition X f (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => T.orbit_simple o X κ ho i) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  obtain ⟨_,z,hz,_,hOpen,_⟩ :=
    exists_original_single_waist_cap_with_native_mask_mass_and_region A T AC Cuts o X κ ho l
      p hp hY i (U i) (hSide i) oi hoi
  let hs := PrimitiveTransport.mappedFiniteCut_simple (B).surface hc (B).curves l
    (physicalCut A X f) (physicalCut_simple A T AC oi X f hoi)
  let hd := PrimitiveTransport.mappedFiniteCut_disjoint (B).surface hc (B).curves l
    (physicalCut A X f) (physicalCut_disjoint A T AC oi X f hoi)
  obtain ⟨hCusp,hOne,hPlanar⟩ := original_pruning_cap_topology_of_small_waist_agreement
    A T AC Cuts o X κ ho hg β δ hAgree p hp hY i (hlen i) (U i) (hSide i) (hGen i) hSmall
    z hz hs hd hOpen
  have hπ : b ≤ Real.pi / 6 := by
    have hExp : 1 ≤ Real.exp 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (zero_le_one : (0:ℝ) ≤ 1)
    refine htrim.trans ((inv_anti₀ (by norm_num : (0:ℝ) < 2) (by linarith)).trans ?_)
    linarith [Real.pi_gt_three]
  exact exists_original_trimmed_nested_attachment_wp_majorant A T AC Cuts o X κ ho l N
    p hp hY U hSide hGen root hRoot i z hz hs hd hOne hCusp hPlanar hOpen δ b hb htrim hπ hδb hlen

end WP.V5.Stage1.PruningAttachment
