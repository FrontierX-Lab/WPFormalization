import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualAmbientFreeFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualProtectedFermiBand
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGeodesicFamily
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

/-! Exact placement of an original smooth positive-length contour on its
given actual nonboundary primitive geodesic in the finite cut. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness WP.Geometry.HyperbolicModel.FreeLoops
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar
open WP.V5.Local.ConformalWitness.ParabolicLoops

namespace WP.Spectral.RelativeGeodesic

/-- The actual radius-zero Fermi track read from any original written
lift projects to the literal unoriented primitive class it represents. -/
theorem original_fermi_zero_trace_eq_primitive_class
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (c : Classes.Primitive Γ) (f : ClosedLoop (OrbitSurface Γ))
    (hRep : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic f)
    (L : C(unitInterval, ℍ)) (γ : Γ)
    (hLift : OrbitSurface.projection Γ ∘ L = f.map)
    (hEnd : L 1 = (γ : SL(2, ℝ)) • L 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    range (fun s : ℝ => OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint 0 s)) = Classes.trace Γ c := by
  let u := Classes.representative Γ c
  let g : Γ := (deckEquiv Γ).symm u.deck
  let P := conjugator γ hγ
  let π := OrbitSurface.projection Γ
  have hu (t : ℝ) : (g : SL(2, ℝ)) • u.axis t = u.axis (t+u.period) := by
    have he := u.translates t
    rw [show u.deck = deckEquiv Γ g from ((deckEquiv Γ).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at he
    exact he
  have hAxis (s : ℝ) : P • fermiPoint 0 s = hyperbolicAxis γ hγ s := by
    have hPoint : fermiPoint 0 s = axis s := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [fermiPoint,axis]
    rw [hPoint]
    rfl
  have hShifted (a : ℝ → ℍ) (ha : Isometry a)
      (hTrans : ∀ t, (γ : SL(2, ℝ)) • a t = a (t+u.period)) :
      range (fun s : ℝ => π (P • fermiPoint 0 s)) = range (π ∘ a) := by
    obtain ⟨r,hr⟩ := axis_eq_shift γ hγ a ha u.period u.period_pos hTrans
    apply Subset.antisymm
    · rintro _ ⟨s,rfl⟩
      refine ⟨s-r,?_⟩
      change π (a (s-r)) = π (P • fermiPoint 0 s)
      rw [hr,hAxis,sub_add_cancel]
    · rintro _ ⟨s,rfl⟩
      refine ⟨s+r,?_⟩
      change π (P • fermiPoint 0 (s+r)) = π (a s)
      rw [hr,hAxis]
  obtain ⟨d,hd | hd⟩ := conjugateOrInverse_of_unorientedFreelyHomotopic Γ _ f hRep
    (primitiveLift Γ u) L rfl hLift g γ (primitiveLift_endpoints Γ u) hEnd
  · let a (t : ℝ) := (d : SL(2, ℝ)) • u.axis t
    have hTrans (t : ℝ) : (γ : SL(2, ℝ)) • a t = a (t+u.period) := by
      change (γ : SL(2, ℝ)) • ((d : SL(2, ℝ)) • u.axis t) = (d : SL(2, ℝ)) • u.axis (t+u.period)
      rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,mul_smul,inv_smul_smul,hu]
    rw [hShifted a ((isometry_smul ℍ (d : SL(2, ℝ))).comp u.isometry) hTrans]
    change range (π ∘ a) = π '' range u.axis
    rw [← range_comp]
    congr 1
    funext t
    exact OrbitSurface.projection_smul Γ d (u.axis t)
  · let a (t : ℝ) := (d : SL(2, ℝ)) • u.axis (-t)
    have hRev : Isometry (fun t : ℝ => u.axis (-t)) := u.isometry.comp (Isometry.of_dist_eq (fun x y => dist_neg_neg x y))
    have hTrans (t : ℝ) : (γ : SL(2, ℝ)) • a t = a (t+u.period) := by
      change (γ : SL(2, ℝ)) • ((d : SL(2, ℝ)) • u.axis (-t)) =
        (d : SL(2, ℝ)) • u.axis (-(t+u.period))
      rw [hd,Subgroup.coe_mul,Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_inv,
        mul_smul,mul_smul,inv_smul_smul,inverse_axis_translates g _ u.period hu]
    rw [hShifted a ((isometry_smul ℍ (d : SL(2, ℝ))).comp hRev) hTrans]
    change range (π ∘ a) = π '' range u.axis
    rw [← range_comp]
    apply Subset.antisymm
    · rintro _ ⟨t,rfl⟩
      exact ⟨-t, (OrbitSurface.projection_smul Γ d (u.axis (-t))).symm⟩
    · rintro _ ⟨t,rfl⟩
      refine ⟨-t,?_⟩
      change π ((d : SL(2, ℝ)) • u.axis (- -t)) = π (u.axis t)
      rw [neg_neg]
      exact OrbitSurface.projection_smul Γ d (u.axis t)

private theorem original_nonNull_deck_endpoint_ne_one
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : basedClass f ≠ 1)
    (L : C(unitInterval, ℍ)) (hL : OrbitSurface.projection Γ ∘ L = f.map)
    (γ : Γ) (hg : L 1 = (γ : SL(2, ℝ)) • L 0) : γ ≠ 1 := by
  intro he
  have hLoop : SubgroupLoops.projectedLoop Γ L γ hg = f := by
    apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
    ext t
    exact congrFun hL t
  apply hf
  rw [← hLoop]
  apply (Loops.fundamentalGroupEquiv Γ (L 0)).injective
  rw [basedClass_projectedLoop]
  calc
    MulOpposite.op γ = MulOpposite.op (1 : Γ) := congrArg MulOpposite.op he
    _ = _ := (map_one (Loops.fundamentalGroupEquiv Γ (L 0))).symm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Start with the unmodified regular primitive representative data of
the original finite cut. Move this one original contour to the exact
nonboundary geodesic while preserving the given different companion classes. -/
theorem exists_actual_smooth_interior_geodesic_placement {ι : Type*} [Finite ι]
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple) (hSmooth : smoothClosedLoop Γ C f)
    (hfInside : f.trace ⊆ relativeInterior Γ C)
    (hPositive : (closedPieceLoopInOrbit f).PositiveHomotopyLength)
    (c : Classes.Primitive Γ)
    (hc : ¬ Classes.trace Γ c ⊆ frontier (imageDomain Γ C))
    (hRep : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit f))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hFixedSimple : ∀ i, (fixed i).Simple)
    (hFixedNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (hFixedDifferent : ∀ i, ¬ (closedPieceLoopInOrbit f).UnorientedFreelyHomotopic (fixed i))
    (hFixedOld : ∀ i, Disjoint (fixed i).trace (closedPieceLoopInOrbit f).trace)
    (hFixedGeodesic : ∀ i, Disjoint (fixed i).trace (Classes.trace Γ c)) :
    ∃ (M : CompactCutIsotopy Γ C) (q : ℝ → ℍ) (γ : Γ) (w : ℝ → ℍ),
      (∀ t : unitInterval, π (q t.val) = (f.map t).val) ∧
      ContDiff ℝ ∞ (fun t => (q t : ℂ)) ∧ (∀ t, deriv (fun x => (q x : ℂ)) t ≠ 0) ∧
      (∀ t, q (t+1) = γ • q t) ∧
      (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range (π ∘ w) = Classes.trace Γ c ∧
      (∃ hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|,
        range w = range (fun s : ℝ => conjugator γ hγ • fermiPoint 0 s)) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  classical
  obtain ⟨q,γ,hq,hReg,hProj,hDeck⟩ := smoothClosedLoop_exists_smooth_regular_deck_lift Γ f hSmooth
  let f₀ := closedPieceLoopInOrbit f
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  let L : C(unitInterval, ℍ) := ⟨fun t => q t.val,hCont.comp continuous_subtype_val⟩
  have hLift : π ∘ L = f₀.map := funext hProj
  have hEnd : L 1 = (γ : SL(2, ℝ)) • L 0 := by
    change q 1 = γ • q 0
    simpa only [zero_add] using hDeck 0
  have hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val| :=
    hyperbolic_of_positiveHomotopyLength Γ f₀ hPositive L hLift γ hEnd
  have hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1) := by
    intro a ha b hb he
    let a' : unitInterval := ⟨a,⟨ha.1,ha.2.le⟩⟩
    let b' : unitInterval := ⟨b,⟨hb.1,hb.2.le⟩⟩
    have h : f.map a' = f.map b' := Subtype.ext ((hProj a').symm.trans (he.trans (hProj b')))
    exact congrArg Subtype.val (hf (show a' ∈ Ico 0 1 from ha) (show b' ∈ Ico 0 1 from hb) h)
  have hTrace : range (π ∘ q) = f₀.trace := original_lift_projected_trace_eq f₀ q hProj γ hDeck
  have hInside (t : ℝ) : π (q t) ∈ interior (imageDomain Γ C) := by
    have ht : π (q t) ∈ f₀.trace := hTrace ▸ mem_range_self t
    obtain ⟨s,hs⟩ := ht
    have hi := hfInside (mem_range_self s)
    rw [finiteCut_relativeInterior_eq Δ F z hz] at hi
    rw [← hs,← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact hi
  choose Lδ δ hLiftδ hEndδ using fun i => exists_deck_lift Γ (fixed i)
  have hExclude (i : ι) (a : Γ) :
      ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ)) := by
    have hPrimitive : ∀ a : Γ, ∀ n : ℕ, 2 ≤ n → a ^ n ≠ δ i := by
      rcases lt_or_eq_of_le (FreeLoops.abs_trace_ge_two Γ (δ i)) with hp | hp
      · exact FreeLoops.primitive_of_simple_hyperbolic_lift Γ (fixed i) (hFixedSimple i)
          (Lδ i) (congrFun (hLiftδ i)) (δ i) (hEndδ i) hp
      · exact primitive_of_simple_parabolic_lift Γ (fixed i) (hFixedSimple i)
          (Lδ i) (congrFun (hLiftδ i)) (δ i) (hEndδ i)
          (original_nonNull_deck_endpoint_ne_one Γ _ (hFixedNonNull i) _ (hLiftδ i) _ (hEndδ i)) hp.symm
    apply different_original_primitive_class_avoids_cyclic_deck Γ γ (δ i) hPrimitive ?_ a
    exact fun he => hFixedDifferent i (original_unorientedFreelyHomotopic_of_deck_conjugacy Γ f₀
      (fixed i) L (Lδ i) hLift (hLiftδ i) γ (δ i) hEnd (hEndδ i) he)
  let P := conjugator γ hγ
  let width := Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))
  let U := interior (imageDomain Γ C) \ ⋃ i, (fixed i).trace
  have hWidth : 0 < width := Real.arsinh_pos_iff.mpr
    (one_div_pos.mpr (Real.sinh_pos_iff.mpr (half_pos (translationLength_pos γ hγ))))
  have hU : IsOpen U := isOpen_interior.sdiff
    (isClosed_iUnion_of_finite fun i => (isCompact_range (fixed i).map.continuous).isClosed)
  have hRail : range (fun s : ℝ => π (P • fermiPoint 0 s)) = Classes.trace Γ c :=
    original_fermi_zero_trace_eq_primitive_class Γ c f₀ hRep L γ hLift hEnd hγ
  have hAxisIn := interiorCutPrimitive_axis_subset Δ F z hz ⟨c,hc⟩
  have hRailIn : Classes.trace Γ c ⊆ interior (imageDomain Γ C) := by
    rw [← componentOrbitImage_eq_domain_interior Δ F z hz]
    exact image_mono hAxisIn
  have hSafe (s : ℝ) : π (P • fermiPoint 0 s) ∈ U := by
    have hRailMem : π (P • fermiPoint 0 s) ∈ Classes.trace Γ c := hRail ▸ mem_range_self s
    refine ⟨hRailIn hRailMem,?_⟩
    intro ho
    obtain ⟨i,hi⟩ := mem_iUnion.mp ho
    exact disjoint_left.mp (hFixedGeodesic i) hi hRailMem
  obtain ⟨lo,hi,hLo,hHi,h0,hBand⟩ := exists_actual_open_protected_fermi_band Γ γ hγ
    0 width (by simpa only [abs_zero] using hWidth) U hU hSafe
  have hOld (i : ι) : Disjoint (fixed i).trace (range (π ∘ q)) := hTrace.symm ▸ hFixedOld i
  obtain ⟨M,w,hMove,hWDeck,hw,hwReg,hwSimple,hWRange,hFix⟩ :=
    exists_actual_free_matrix_fermi_parallel_placement_in_protected_band Δ F z hz γ hγ q hq hReg
      hSimple hDeck hInside fixed hFixedNonNull δ Lδ hLiftδ hEndδ hExclude width lo hi 0 hLo hHi h0 le_rfl
      hOld hBand
  have hFinal : range (π ∘ w) = Classes.trace Γ c := by
    rw [range_comp,hWRange,← range_comp]
    exact hRail
  exact ⟨M,q,γ,w,hProj,hq,hReg,hDeck,hMove,hWDeck,hw,hwReg,hwSimple,hFinal,⟨hγ,hWRange⟩,hFix⟩

end WP.Spectral.RelativeGeodesic
