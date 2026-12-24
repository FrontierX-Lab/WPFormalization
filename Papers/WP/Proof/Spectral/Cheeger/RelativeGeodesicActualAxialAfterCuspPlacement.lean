import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialFamiliesPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAxialClassTerminalBlock
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCanonicalCuffBand
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeter

/-! The original axial family can be placed after earlier ambient motion,
fixing the actual cusp parallels and keeping its collars clear of the cusp tails. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
open Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicCollar
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- A nontrivial actual parabolic deck, including all its original
conjugates, cannot lie in the cyclic group of an actual axial deck. -/
theorem original_parabolic_deck_avoids_axial_powers
    {G : Subgroup SL(2, ℝ)} (γ δ d : G)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hδ : |Matrix.trace (δ : SL(2, ℝ)).val| = 2) (hδNe : δ ≠ 1) :
    ((d⁻¹ * δ * d : G) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ)) := by
  intro hm
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hm
  have hTrace : |Matrix.trace (((γ : SL(2, ℝ)) ^ n).val)| = 2 := by
    rw [hn]
    change |Matrix.trace (((d : SL(2, ℝ))⁻¹ * δ * d).val)| = 2
    simpa only [inv_inv] using
      (congrArg abs (trace_conjugate (δ : SL(2, ℝ)) (d : SL(2, ℝ))⁻¹)).trans hδ
  have hNe : n ≠ 0 := by
    intro h
    rw [h,zpow_zero] at hn
    apply hδNe
    apply Subtype.ext
    change (δ : SL(2, ℝ)) = 1
    calc
      (δ : SL(2, ℝ)) = d * ((d : SL(2, ℝ))⁻¹ * δ * d) * (d : SL(2, ℝ))⁻¹ := by group
      _ = 1 := by
        have he : (d : SL(2, ℝ))⁻¹ * δ * d = 1 := hn.symm
        rw [he,mul_one,mul_inv_cancel]
  let axis := hyperbolicAxis γ hγ
  let ell := translationLength (γ : SL(2, ℝ))
  have hEll := translationLength_pos γ hγ
  have hTranslate := zpow_smul_axis (γ : SL(2, ℝ)) axis ell (hyperbolicAxis_translates γ hγ) n
  have hHyper : 2 < |Matrix.trace (((γ : SL(2, ℝ)) ^ n).val)| := by
    rcases lt_or_gt_of_ne hNe with h | h
    · have hr : (n : ℝ) < 0 := by exact_mod_cast h
      have hIso : Isometry (fun t : ℝ => axis (-t)) :=
        (isometry_hyperbolicAxis γ hγ).comp ((isometry_neg : Isometry fun t : ℝ => -t))
      apply hyperbolic_of_positive_axis ((γ : SL(2, ℝ)) ^ n) _ hIso (-(n : ℝ) * ell)
        (mul_pos (neg_pos.mpr hr) hEll)
      intro t
      rw [hTranslate]
      congr 1
      ring
    · have hr : (0 : ℝ) < n := by exact_mod_cast h
      exact hyperbolic_of_positive_axis ((γ : SL(2, ℝ)) ^ n) axis
        (isometry_hyperbolicAxis γ hγ) ((n : ℝ)*ell) (mul_pos hr hEll) hTranslate
  rw [hTrace] at hHyper
  exact (lt_irrefl (2 : ℝ)) hHyper

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ
local notation "X" => Space Γ C

include hs hd hz in
/-- The original axial classes following an earlier compact motion,
with the actual post-motion cusp contours fixed on every sheet and the
whole successive axial compression kept disjoint from the closed cusp carrier. -/
theorem exists_actual_original_axial_class_terminal_blocks_preserving_companions
    {ι : Type*} [Finite ι] {n m : ℕ} (nClass : Fin m → ℕ) (hn : ∀ j, 0 < nClass j)
    (idx : Fin n ≃ (Σ j : Fin m, Fin (nClass j)))
    (f : Fin n → ClosedLoop X)
    (hSimple : ∀ i, (f i).Simple) (hSmooth : ∀ i, smoothClosedLoop Γ C (f i))
    (hInside : ∀ i, (f i).trace ⊆ relativeInterior Γ C)
    (hDis : Pairwise (fun i j => Disjoint (f i).trace (f j).trace))
    (c : Fin m → Classes.Primitive Γ) (hc : Injective c)
    (hRep : ∀ j i, (primitiveLoop Γ (Classes.representative Γ (c j))).UnorientedFreelyHomotopic
      (closedPieceLoopInOrbit (f (idx.symm ⟨j,i⟩))))
    (base : CompactCutIsotopy Γ C)
    (companion : ι → ClosedLoop (OrbitSurface Γ))
    (hPNonNull : ∀ a, basedClass (companion a) ≠ 1)
    (δP : ι → Γ) (LP : ι → C(unitInterval, ℍ)) (hPLift : ∀ a, π ∘ LP a = (companion a).map)
    (hPEnd : ∀ a, LP a 1 = (δP a : SL(2, ℝ)) • LP a 0)
    (hParabolic : ∀ a, |Matrix.trace (δP a : SL(2, ℝ)).val| = 2)
    (hNotIdentity : ∀ a, δP a ≠ 1)
    (carrier : Set (OrbitSurface Γ)) (hCarrier : IsClosed carrier)
    (hPIn : ∀ a, (companion a).trace ⊆ carrier)
    (hCAvoid : ∀ j, Disjoint (Classes.trace Γ (c j)) carrier)
    (hPOld : ∀ a i, Disjoint (companion a).trace
      (base.map 1 '' (closedPieceLoopInOrbit (f i)).trace)) :
    ∃ (A : CompactCutIsotopy Γ C)
      (B : ∀ j, AxialClassTerminalBlock (fun i => f (idx.symm ⟨j,i⟩)) (c j)),
      (∀ j, (B j).initialMotion = base.followedBy A) ∧
      (∀ k, Pairwise fun j l => Disjoint ((B j).region k) ((B l).region k)) ∧
      (∀ j k, Disjoint ((B j).region k) carrier) ∧
      ∀ a (t : unitInterval) x, π x ∈ (companion a).trace → A.coverLift (t,x) = x := by
  classical
  let raw (j : Fin m) := Classes.representative Γ (c j)
  let γ (j : Fin m) := (deckEquiv Γ).symm (raw j).deck
  have hRaw (j : Fin m) : (raw j).deck = deckEquiv Γ (γ j) :=
    ((deckEquiv Γ).apply_symm_apply (raw j).deck).symm
  let hγ (j : Fin m) := representedAxis_hyperbolic Γ (raw j) (γ j) (hRaw j)
  let P (j : Fin m) := conjugator (γ j) (hγ j)
  let width (j : Fin m) := Real.arsinh (1 / Real.sinh (translationLength (γ j : SL(2, ℝ)) / 2))
  let T (j : Fin m) := Classes.trace Γ (c j)
  have hAxis (j : Fin m) : π '' range (hyperbolicAxis (γ j) (hγ j)) = T j :=
    congrArg (fun A : Set ℍ => π '' A) (representedAxis_range_eq Γ (raw j) (γ j) (hγ j) (hRaw j)).symm
  have hCompact (j : Fin m) : IsCompact (T j) := by
    let ell := translationLength (γ j : SL(2, ℝ))
    let q (t : ℝ) := π (hyperbolicAxis (γ j) (hγ j) t)
    have hPer : Periodic q ell := by
      intro t
      change π (hyperbolicAxis (γ j) (hγ j) (t+ell)) = π (hyperbolicAxis (γ j) (hγ j) t)
      rw [← hyperbolicAxis_translates (γ j) (hγ j)]
      exact OrbitSurface.projection_smul Γ (γ j) _
    rw [← hAxis j,← range_comp]
    change IsCompact (range q)
    rw [← hPer.image_Icc (translationLength_pos (γ j) (hγ j)) 0]
    exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp
      (isometry_hyperbolicAxis (γ j) (hγ j)).continuous)
  have hOrbitSimple (i : Fin n) : (closedPieceLoopInOrbit (f i)).Simple :=
    fun _ ha _ hb h => hSimple i ha hb (Subtype.ext h)
  have hOrbitDis : Pairwise (fun i j => Disjoint (closedPieceLoopInOrbit (f i)).trace
      (closedPieceLoopInOrbit (f j)).trace) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact disjoint_left.mp (hDis hij) (mem_range_self s) ⟨t,Subtype.ext ht⟩
  have hTraceDis : Pairwise (Disjoint on T) := by
    intro j l hjl
    let i : Fin (nClass j) := ⟨0,hn j⟩
    let k : Fin (nClass l) := ⟨0,hn l⟩
    have he : idx.symm ⟨j,i⟩ ≠ idx.symm ⟨l,k⟩ := by
      intro h
      exact hjl (congrArg Sigma.fst (idx.symm.injective h))
    exact primitiveClass_traces_disjoint_of_ne Γ (c j) (c l) (hc.ne hjl) _ _
      (hOrbitSimple _) (hOrbitSimple _) (hRep j i) (hRep l k) (hOrbitDis he)
  obtain ⟨sep,hSep,hSepDis⟩ := exists_pairwise_disjoint_chart_thickenings T hCompact hTraceDis
  have hW (j : Fin m) : 0 < width j := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos (γ j) (hγ j)))))
  have hSide (j : Fin m) : ∃ ε, 0 < ε ∧ ε ≤ width j ∧
      ((∀ r ∈ Ioo 0 ε, ∀ s : ℝ, π (P j • fermiPoint r s) ∈ interior (imageDomain Γ C)) ∨
        ∀ r ∈ Ioo (-ε) 0, ∀ s : ℝ, π (P j • fermiPoint r s) ∈ interior (imageDomain Γ C)) := by
    by_cases hCuff : T j ⊆ frontier (imageDomain Γ C)
    · obtain ⟨ε,hε,hWidth,h⟩ := exists_actual_cuff_representative_inward_fermi_band Δ F hs hd z hz
        (c j) hCuff ∅ isCompact_empty (empty_subset _)
      exact ⟨ε,hε,hWidth,h.elim (fun h => Or.inl (fun r hr s => (h r hr s).1))
        (fun h => Or.inr (fun r hr s => (h r hr s).1))⟩
    · have hAxisIn := interiorCutPrimitive_axis_subset Δ F z hz ⟨c j,hCuff⟩
      have hT : T j ⊆ interior (imageDomain Γ C) := by
        rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
        exact image_mono hAxisIn
      have hZero (s : ℝ) : π (P j • fermiPoint 0 s) ∈ interior (imageDomain Γ C) := by
        have h : fermiPoint 0 s = axis s := by
          apply UpperHalfPlane.ext
          apply Complex.ext <;> simp [fermiPoint,axis]
        have he : P j • fermiPoint 0 s = hyperbolicAxis (γ j) (hγ j) s := by rw [h]; rfl
        rw [he]
        exact hT (hAxis j ▸ mem_image_of_mem π (mem_range_self s))
      obtain ⟨a,b,_,hb,h0,hBand⟩ := exists_actual_open_protected_fermi_band Γ (γ j) (hγ j)
        0 (width j) (by simpa only [abs_zero] using hW j) _ isOpen_interior hZero
      exact ⟨b,h0.2,hb.le,Or.inl fun r hr s => hBand r ⟨h0.1.trans hr.1,hr.2⟩ s⟩
  choose ε hε hεWidth hSide using hSide
  have hClear (j : Fin m) : ∃ d : ℝ, 0 < d ∧ cthickening d (T j) ⊆ carrierᶜ :=
    (hCompact j).exists_cthickening_subset_open hCarrier.isOpen_compl
      (fun _ hx hc => disjoint_left.mp (hCAvoid j) hx hc)
  choose d hD hClear using hClear
  let ρ (j : Fin m) := min (ε j / 2) (min (sep j / 2) (d j))
  have hρSep (j : Fin m) : ρ j < sep j :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (hSep j))
  have hρClear (j : Fin m) : Disjoint (cthickening (ρ j) (T j)) carrier :=
    disjoint_left.mpr fun _ hx hc => hClear j
      (cthickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _ hx) hc
  have hρPos (j : Fin m) : 0 < ρ j := lt_min (half_pos (hε j)) (lt_min (half_pos (hSep j)) (hD j))
  have hρε (j : Fin m) : ρ j < ε j :=
    (min_le_left _ _).trans_lt (half_lt_self (hε j))
  have hρWidth (j : Fin m) : ρ j ≤ width j := (hρε j).le.trans (hεWidth j)
  have hOuterDis : Pairwise (fun j l => Disjoint (cthickening (ρ j) (T j)) (cthickening (ρ l) (T l))) := by
    refine fun j l hjl => (hSepDis hjl).mono ?_ ?_
    · exact cthickening_subset_thickening' (hSep j) (hρSep j) _
    · exact cthickening_subset_thickening' (hSep l) (hρSep l) _
  have hBand (j : Fin m) : ∃ lo hi R₀ : ℝ, -(ρ j) < lo ∧ hi < ρ j ∧ R₀ ∈ Ioo lo hi ∧
      ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r ∈ Ioo lo hi, ∀ s : ℝ,
        π (P j • fermiPoint (a*r) s) ∈ interior (imageDomain Γ C) := by
    have hHalf : ρ j / 2 < ε j := (half_lt_self (hρPos j)).trans (hρε j)
    rcases hSide j with h | h
    · refine ⟨0,ρ j/2,ρ j/4,neg_lt_zero.mpr (hρPos j),half_lt_self (hρPos j),
        ⟨by linarith only [hρPos j],by linarith only [hρPos j]⟩,?_⟩
      intro a ha ha' r hr s
      exact h (a*r) ⟨mul_pos ha hr.1,
        (mul_le_of_le_one_left hr.1.le ha').trans_lt (hr.2.trans hHalf)⟩ s
    · refine ⟨-(ρ j/2),0,-(ρ j/4),by linarith only [hρPos j],hρPos j,
        ⟨by linarith only [hρPos j],by linarith only [hρPos j]⟩,?_⟩
      intro a ha ha' r hr s
      have hLower : -ε j < r := (neg_lt_neg hHalf).trans hr.1
      have he : r ≤ a*r := by simpa only [one_mul] using mul_le_mul_of_nonpos_right ha' hr.2.le
      exact h (a*r) ⟨hLower.trans_le he,mul_neg_of_pos_of_neg ha hr.2⟩ s
  choose lo hi R₀ hLo hHi hR₀ hScaled using hBand
  let fClass (j : Fin m) (i : Fin (nClass j)) := f (idx.symm ⟨j,i⟩)
  choose q rev hq hReg hDeck hProj hQSimple hQRange using fun j i =>
    exists_actual_aligned_regular_lift_of_primitive_representative (fClass j i)
      (hSimple (idx.symm ⟨j,i⟩)) (hSmooth (idx.symm ⟨j,i⟩)) (c j) (hRep j i)
  have hQInside (j : Fin m) (i : Fin (nClass j)) (t : ℝ) :
      π (q j i t) ∈ interior (imageDomain Γ C) := by
    have he : π (q j i t) ∈ (closedPieceLoopInOrbit (fClass j i)).trace :=
      hQRange j i ▸ mem_range_self t
    obtain ⟨s,hs'⟩ := he
    have hh := hInside (idx.symm ⟨j,i⟩) (mem_range_self s)
    rw [finiteCut_relativeInterior_eq Δ F z hz] at hh
    rw [← hs',← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact hh
  have hPair : Pairwise (fun a b : (Σ j : Fin m, Fin (nClass j)) =>
      Disjoint (range (π ∘ q a.1 a.2)) (range (π ∘ q b.1 b.2))) := by
    intro a b hab
    rw [hQRange,hQRange]
    apply disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    have he : (fClass b.1 b.2).map t = (fClass a.1 a.2).map s := Subtype.ext ht
    exact disjoint_left.mp (hDis (fun h => hab (idx.symm.injective h))) (mem_range_self s) ⟨t,he⟩
  have hClasses : Pairwise (fun j l => ∀ a : Γ,
      ((a⁻¹ * γ l * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ j : SL(2, ℝ))) := by
    intro j l hjl a
    have hPrimitive : ∀ b : Γ, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ γ l := by
      intro b k hk he
      apply (raw l).primitive (deckEquiv Γ b) k hk
      rw [← map_pow,he,← hRaw]
    apply different_original_primitive_class_avoids_cyclic_deck Γ (γ j) (γ l) hPrimitive ?_ a
    rintro ⟨d,he | he⟩
    · apply hjl
      apply hc
      rw [← Classes.class_representative Γ (c j),← Classes.class_representative Γ (c l)]
      apply (Classes.class_eq_iff Γ (raw j) (raw l)).mpr
      refine ⟨deckEquiv Γ d,Or.inl ?_⟩
      rw [hRaw j,hRaw l]
      simpa only [map_mul,map_inv] using congrArg (deckEquiv Γ) he
    · apply hjl
      apply hc
      rw [← Classes.class_representative Γ (c j),← Classes.class_representative Γ (c l)]
      apply (Classes.class_eq_iff Γ (raw j) (raw l)).mpr
      refine ⟨deckEquiv Γ d,Or.inr ?_⟩
      rw [hRaw j,hRaw l]
      simpa only [map_mul,map_inv] using congrArg (deckEquiv Γ) he
  let Rail (j : Fin m) (r : ℝ) := range (fun s : ℝ => π (P j • fermiPoint r s))
  have hRailIn (j : Fin m) (r : ℝ) (hr : r ∈ Ioo (lo j) (hi j)) :
      Rail j r ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s,rfl⟩
    simpa only [one_mul] using hScaled j 1 zero_lt_one le_rfl r hr s
  have hRailInTube (j : Fin m) (r : ℝ) (hr : r ∈ Ioo (lo j) (hi j)) :
      Rail j r ⊆ cthickening (ρ j) (Classes.trace Γ (c j)) := by
    rintro _ ⟨s,rfl⟩
    apply thickening_subset_cthickening (ρ j) _
    change π (P j • fermiPoint r s) ∈ thickening (ρ j) (T j)
    rw [← hAxis j]
    apply (mem_thickening_iff_infDist_lt ((range_nonempty (hyperbolicAxis (γ j) (hγ j))).image π)).mpr
    change π (P j • fermiPoint r s) ∈ {x | infDist x (π '' range (hyperbolicAxis (γ j) (hγ j))) < ρ j}
    rw [← projection_image_metric_tube Γ _ (range_nonempty (hyperbolicAxis (γ j) (hγ j))) (ρ j)]
    refine ⟨P j • fermiPoint r s,?_,rfl⟩
    change infDist (P j • fermiPoint r s) (range (hyperbolicAxis (γ j) (hγ j))) < ρ j
    rw [show infDist (P j • fermiPoint r s) (range (hyperbolicAxis (γ j) (hγ j))) = |r| from
      by simpa only [one_mul] using conjugated_fermi_axis_distance (γ j) (hγ j) 1 r s]
    exact abs_lt.mpr ⟨(hLo j).trans hr.1,hr.2.trans (hHi j)⟩
  have hSeparated : Pairwise (fun j l : Fin m => ∀ r ∈ Ioo (lo j) (hi j),
      ∀ s ∈ Ioo (lo l) (hi l), Disjoint (Rail j r) (Rail l s)) := by
    intro j l hjl r hr s hs
    exact (hOuterDis hjl).mono (hRailInTube j r hr) (hRailInTube l s hs)
  let p (j : Fin m) (i : Fin (nClass j)) (t : ℝ) := base.coverLift (1,q j i t)
  have hpData (j : Fin m) (i : Fin (nClass j)) := base.regular_endpoint_coverLift (q j i) (hq j i) (hReg j i)
  have hp (j : Fin m) (i : Fin (nClass j)) : ContDiff ℝ ∞ (fun t => (p j i t : ℂ)) := (hpData j i).1
  have hpReg (j : Fin m) (i : Fin (nClass j)) : ∀ t, deriv (fun s => (p j i s : ℂ)) t ≠ 0 :=
    (hpData j i).2.1
  have hpSimple (j : Fin m) (i : Fin (nClass j)) : InjOn (π ∘ p j i) (Ico (0 : ℝ) 1) :=
    (hpData j i).2.2 _ (hQSimple j i)
  have hpDeck (j : Fin m) (i : Fin (nClass j)) (t : ℝ) : p j i (t+1) = γ j • p j i t := by
    change base.coverLift (1,q j i (t+1)) = _
    rw [hDeck,base.coverLift_smul]
  have hpProj (j : Fin m) (i : Fin (nClass j)) (t : ℝ) :
      π (p j i t) = base.map 1 (π (q j i t)) := base.coverLift_projected 1 (q j i t)
  have hpInside (j : Fin m) (i : Fin (nClass j)) (t : ℝ) :
      π (p j i t) ∈ interior (imageDomain Γ C) := by
    rw [hpProj]
    exact base.mapsTo_actual_cut_interior 1 (hQInside j i t)
  have hpImage (j : Fin m) (i : Fin (nClass j)) : range (π ∘ p j i) = base.map 1 '' range (π ∘ q j i) := by
    rw [← range_comp]
    exact congrArg range (funext (hpProj j i))
  have hpPair : Pairwise (fun a b : (Σ j : Fin m, Fin (nClass j)) =>
      Disjoint (range (π ∘ p a.1 a.2)) (range (π ∘ p b.1 b.2))) := by
    intro a b hab
    rw [hpImage,hpImage]
    exact disjoint_image_of_injective (base.map 1).injective (hPair hab)
  have hPost (a : ι) (j : Fin m) (i : Fin (nClass j)) :
      Disjoint (companion a).trace (range (π ∘ p j i)) := by
    rw [hpImage,hQRange]
    exact hPOld a _
  have hPRail (a : ι) (j : Fin m) (r : ℝ) (hr : r ∈ Ioo (lo j) (hi j)) :
      Disjoint (Rail j r) (companion a).trace :=
    (hρClear j).mono (hRailInTube j r hr) (hPIn a)
  obtain ⟨A,r,hDistinct,hRad,hPlaced,hProtected⟩ :=
    exists_actual_axial_families_placement_preserving_companions Δ F z hz nClass γ hγ
      p hp hpReg hpSimple hpDeck hpInside hpPair hClasses companion hPNonNull δP LP hPLift hPEnd
      (fun j a b => original_parabolic_deck_avoids_axial_powers (γ j) (δP a) b
        (hγ j) (hParabolic a) (hNotIdentity a)) hPost
      ρ lo hi R₀ hLo hHi hR₀ hρWidth hRailIn hSeparated hPRail
  let global := base.followedBy A
  have hGlobal (j : Fin m) (i : Fin (nClass j)) :
      range (fun t : ℝ => global.coverLift (1,q j i t)) =
        range (fun s : ℝ => P j • fermiPoint (r j i) s) := by
    have he : (fun t : ℝ => global.coverLift (1,q j i t)) =
        (fun t : ℝ => A.coverLift (1,p j i t)) := by
      funext t
      exact base.coverLift_followedBy A 1 (q j i t)
    rw [he]
    exact hPlaced j i
  have hBlocks (j : Fin m) : ∃ B : AxialClassTerminalBlock (fClass j) (c j), B.initialMotion = global ∧
      ∀ k, B.region k ⊆ cthickening (ρ j) (Classes.trace Γ (c j)) :=
    exists_actual_axial_class_terminal_block_of_placed (hn j) (fClass j) (c j) global (ρ j) (hρPos j)
      (q j) (rev j) (hq j) (hQSimple j) (hProj j) (r j) (hDistinct j)
      (fun i => abs_lt.mpr ⟨(hLo j).trans (hRad j i).1,(hRad j i).2.trans (hHi j)⟩)
      (hρWidth j) (hDeck j) (hGlobal j) (fun a ha ha' i s => hScaled j a ha ha' (r j i) (hRad j i) s)
  choose B hBA hBWidth using hBlocks
  exact ⟨A,B,hBA,fun k _ _ h => (hOuterDis h).mono (hBWidth _ k) (hBWidth _ k),
    fun j k => (hρClear j).mono_left (hBWidth j k),hProtected⟩

end WP.Spectral.RelativeGeodesic
