import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGraphPerimeter
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicGlobalPerimeterLocal

/-! Arbitrarily small localized perimeter tests in actual Fermi graph charts. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Filter Set MeasureTheory
open scoped ENNReal _root_.Topology ContDiff
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain
open WP.V5.Stage1.FermiCollar WP.Analysis.RelaxedCheeger
open scoped UpperHalfPlane MatrixGroups NNReal

/-- A compact portion of an actual graph can be charged inside any positive
metric neighborhood of that portion. The radial strip can be shrunk to
fit the neighborhood without changing its transverse measure. -/
theorem fermi_graph_compact_interface_tube
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell)
    (g : ℝ → ℝ) (hg : Continuous g) {R : ℝ} (hR : 0 < R)
    {T : Set ℝ} (hT : IsCompact T)
    (hC : fermiGraphTube A ell g '' (Icc (-R) R ×ˢ T) ⊆ C)
    (hinj : InjOn (OrbitSurface.projection Γ ∘ fermiGraphTube A ell g)
      (Icc (-R) R ×ˢ T))
    {D : Set (Space Γ C)}
    (hleft : ∀ t ∈ T, ∀ r ∈ Ioo (-R) 0,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∉ D)
    (hright : ∀ t ∈ T, ∀ r ∈ Ioo 0 R,
      projection Γ C base (fermiGraphTube A ell g (r, t)) ∈ D)
    {L : ℝ≥0} {B q δ : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (hδ : 0 < δ)
    (hLip : LipschitzOnWith L g T) (hcosh : ∀ t ∈ T, Real.cosh (g t) ≤ B)
    (hsharp : (L : ℝ) + ell * B ≤ q * ell) :
    let K := (fun t => projection Γ C base (fermiGraphTube A ell g (0, t))) '' T
    Nonempty (CompactInterfaceTube (canonicalArea Γ C) D K (Metric.thickening δ K)
      (ENNReal.ofReal q)) := by
  let K := (fun t => projection Γ C base (fermiGraphTube A ell g (0, t))) '' T
  let s := min R (δ / 2)
  have hs : 0 < s := lt_min hR (half_pos hδ)
  have hsR : s ≤ R := min_le_left _ _
  have hsδ : s < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hsub : Icc (-s) s ×ˢ T ⊆ Icc (-R) R ×ˢ T :=
    prod_mono (Icc_subset_Icc (neg_le_neg hsR) hsR) Subset.rfl
  have hzero : 0 ∈ Icc (-s) s := ⟨neg_nonpos.mpr hs.le, hs.le⟩
  have hC0 (t : ℝ) (ht : t ∈ T) : fermiGraphTube A ell g (0, t) ∈ C :=
    hC (mem_image_of_mem _ (hsub ⟨hzero, ht⟩))
  have hSm : Ioc (-s) s ×ˢ T ⊆ Icc (-s) s ×ˢ T :=
    prod_mono Ioc_subset_Icc_self Subset.rfl
  obtain ⟨Ψ, hΨ, harea, hunit, hout, hin⟩ :=
    exists_fermi_graph_transverse_tube Γ C hInv hc base A hell g hg (neg_lt_zero.mpr hs) hs
      hT.measurableSet ((image_mono hsub).trans hC) (hinj.mono (hSm.trans hsub))
      (fun t ht r hr => hleft t ht r ⟨lt_of_le_of_lt (neg_le_neg hsR) hr.1, hr.2⟩)
      (fun t ht r hr => hright t ht r ⟨hr.1, hr.2.trans_le hsR⟩)
      (m := ell) (fun p _ => le_mul_of_one_le_right hell.le (Real.one_le_cosh _))
  have hnear : (projection Γ C base ∘ fermiGraphTube A ell g) '' (Ioc (-s) s ×ˢ T) ⊆
      Metric.thickening δ K := by
    rintro _ ⟨⟨r, t⟩, hrt, rfl⟩
    refine Metric.mem_thickening_iff.mpr ⟨_, mem_image_of_mem _ hrt.2, ?_⟩
    have hCrt : fermiGraphTube A ell g (r, t) ∈ C :=
      hC (mem_image_of_mem _ (hSm.trans hsub hrt))
    have hd :
        dist (projection Γ C base (fermiGraphTube A ell g (r, t)))
          (projection Γ C base (fermiGraphTube A ell g (0, t))) ≤ |r| := by
      change dist (projection Γ C base (fermiGraphTube A ell g (r, t))).val
        (projection Γ C base (fermiGraphTube A ell g (0, t))).val ≤ |r|
      rw [projection_val_of_mem Γ C base _ hCrt, projection_val_of_mem Γ C base _ (hC0 _ hrt.2)]
      refine (OrbitSurface.dist_projection_le Γ _ _).trans ?_
      rw [fermiGraphTube, fermiGraphTube, dist_smul,
        (fermiPoint_isometry_normal (ell * t)).dist_eq, dist_add_right, Real.dist_eq, sub_zero]
    exact hd.trans_lt ((abs_le.mpr ⟨hrt.1.1.le, hrt.1.2⟩).trans_lt hsδ)
  refine ⟨⟨volume.restrict T, ⟨?_⟩, Ψ, hΨ, -s, s, neg_lt_zero.mpr hs, hs,
    ENNReal.ofReal ell, harea.trans (Measure.restrict_mono hnear le_rfl),
    (ae_restrict_mem hT.measurableSet).mono hunit,
    (ae_restrict_mem hT.measurableSet).mono hout, (ae_restrict_mem hT.measurableSet).mono hin,
    ?_⟩⟩
  · rw [Measure.restrict_apply_univ]
    exact hT.measure_lt_top
  · rw [Measure.restrict_apply_univ, ← mul_assoc, ← ENNReal.ofReal_mul hq]
    exact (fermi_graph_hausdorff_length_le_of_set Γ C base A hell.le g hB hLip hcosh hC0).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hsharp) zero_le)

/-- A tangent-aligned lift at an interior regular point gives actual local
tests on the original surface for every compact subset of the level near the
point. The ambient covering supplies the required local injectivity. -/
theorem exists_compact_interface_tube_neighborhood_of_aligned_regular_level
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (u : Space Γ C → ℝ) (x : Space Γ C) (A : SL(2, ℝ))
    (hInterior : A • fermiPoint 0 0 ∈ interior C)
    (hx : x = projection Γ C base (A • fermiPoint 0 0))
    (hregular :
      let v := fun p : ℝ × ℝ => u (projection Γ C base (A • fermiPoint p.1 p.2))
      ContDiffAt ℝ 1 v (0, 0) ∧ 0 < fderiv ℝ v (0, 0) (1, 0) ∧
        fderiv ℝ v (0, 0) (0, 1) = 0)
    {q : ℝ} (hq : 1 < q) :
    ∃ O : Set (Space Γ C), IsOpen O ∧ x ∈ O ∧
      (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) ({y | u y = u x} ∩ O) ≠ ⊤ ∧
      ∀ K ⊆ {y | u y = u x} ∩ O, IsCompact K → ∀ δ > 0,
        Nonempty (CompactInterfaceTube (canonicalArea Γ C) {y | u x < u y} K
          (Metric.thickening δ K) (ENNReal.ofReal q)) := by
  let v := fun p : ℝ × ℝ => u (projection Γ C base (A • fermiPoint p.1 p.2))
  let η := (q - 1) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr hq)
  obtain ⟨g, d₀, R₀, hd₀, hR₀, hg, hg0, hLip, hcosh, hgraph⟩ :=
    exists_flat_regular_radial_level_graph v hregular.1 hregular.2.1 hregular.2.2 hη
  let H := fermiGraphTubeHomeomorph A 1 one_ne_zero g hg
  let z := A • fermiPoint 0 0
  let π := OrbitSurface.projection Γ
  have hH (r t : ℝ) : H (r, t) = fermiGraphTube A 1 g (r, t) := rfl
  have hz : H (0, 0) = z := by rw [hH]; simp [fermiGraphTube, hg0, z]
  obtain ⟨V, hV, hzV, hInj⟩ :=
    (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.isLocallyInjective z
  have hnhds : H ⁻¹' (V ∩ interior C) ∈ 𝓝 ((0, 0) : ℝ × ℝ) :=
    ((hV.inter isOpen_interior).preimage H.continuous).mem_nhds (by
      rw [mem_preimage, hz]
      exact ⟨hzV, hInterior⟩)
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hnhds
  let s := min (R₀ / 2) (ρ / 2)
  let d := min d₀ (ρ / 2)
  have hs : 0 < s := lt_min (half_pos hR₀) (half_pos hρ)
  have hd : 0 < d := lt_min hd₀ (half_pos hρ)
  have hsR : s < R₀ := (min_le_left _ _).trans_lt (half_lt_self hR₀)
  have hsρ : s < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hdρ : d < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  let T := Metric.closedBall (0 : ℝ) d
  have hTd : T ⊆ Metric.closedBall (0 : ℝ) d₀ := Metric.closedBall_subset_closedBall
    (min_le_left _ _)
  have hzero : 0 ∈ Icc (-s) s := ⟨neg_nonpos.mpr hs.le, hs.le⟩
  have hRad (r : ℝ) (hr : r ∈ Icc (-s) s) : dist r 0 ≤ s := by
    rwa [Real.dist_eq, sub_zero, abs_le]
  have hU {r t : ℝ} (hr : r ∈ Icc (-s) s) (ht : t ∈ T) : H (r, t) ∈ V ∩ interior C := by
    apply hρsub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(hRad r hr).trans_lt hsρ, ht.trans_lt hdρ⟩
  have hCrt {r t : ℝ} (hr : r ∈ Icc (-s) s) (ht : t ∈ T) :
      fermiGraphTube A 1 g (r, t) ∈ C :=
    hH r t ▸ interior_subset (hU hr ht).2
  have hSub : Ioo (-s) s ×ˢ Metric.ball (0 : ℝ) d ⊆ Icc (-s) s ×ˢ T :=
    prod_mono Ioo_subset_Icc_self Metric.ball_subset_closedBall
  let O₀ := π '' (H '' (Ioo (-s) s ×ˢ Metric.ball (0 : ℝ) d))
  let O := (Subtype.val : Space Γ C → OrbitSurface Γ) ⁻¹' O₀
  have hO : IsOpen O :=
    ((OrbitSurface.isOpenQuotientMap_projection Γ).isOpenMap _
      (H.isOpenMap _ (isOpen_Ioo.prod Metric.isOpen_ball))).preimage continuous_subtype_val
  have hxO : x ∈ O := by
    have hp : x.val = π (H (0, 0)) := by
      rw [hx, hz, projection_val_of_mem Γ C base _ (interior_subset hInterior)]
    refine mem_preimage.mpr ⟨H (0, 0), ⟨(0, 0), ?_, rfl⟩, hp.symm⟩
    exact ⟨⟨neg_lt_zero.mpr hs, hs⟩, Metric.mem_ball_self hd⟩
  have hval : v (0, 0) = u x := congrArg u hx.symm
  have hrel (r t : ℝ) : v (r + g t, t) = u (projection Γ C base (H (r, t))) := by
    rw [hH]
    simp [v, fermiGraphTube]
  let curve := fun t : ℝ => projection Γ C base (fermiGraphTube A 1 g (0, t))
  let curveT : T → Space Γ C := fun t => curve t.val
  have hcT : Continuous curveT := by
    have hcont : Continuous (fun t : T => fermiGraphTube A 1 g (0, t.val)) := by
      let k : T → ℝ × ℝ := fun t => (0, t.val)
      have hk : Continuous k := continuous_const.prodMk continuous_subtype_val
      rw [show (fun t : T => fermiGraphTube A 1 g (0, t.val)) = H ∘ k from
        funext fun t => (hH 0 t.val).symm]
      exact H.continuous.comp hk
    exact (continuousOn_projection Γ C base).comp_continuous hcont
      (fun t => hCrt hzero t.property)
  have hcover : {y | u y = u x} ∩ O ⊆ curve '' T := by
    intro y hy
    obtain ⟨w, ⟨⟨r, t⟩, hrt, rfl⟩, hyπ⟩ := hy.2
    obtain ⟨hr, ht⟩ := hSub hrt
    have he : projection Γ C base (H (r, t)) = y :=
      Subtype.ext ((projection_val_of_mem Γ C base _ ((hH r t).symm ▸ hCrt hr ht)).trans hyπ)
    have heval : v (r + g t, t) = v (0, 0) := by
      rw [hrel, he, hval]
      exact hy.1
    have hr0 : r = 0 := ((hgraph t (hTd ht) r ((hRad r hr).trans_lt hsR)).1).mp heval
    rw [hr0, hH] at he
    exact ⟨t, ht, he⟩
  have hT : IsCompact T := isCompact_closedBall _ _
  have hfinite : (Measure.hausdorffMeasure 1 : Measure (Space Γ C))
      ({y | u y = u x} ∩ O) ≠ ⊤ := by
    refine ((measure_mono hcover).trans_lt ?_).ne
    refine (fermi_graph_hausdorff_length_le_of_set Γ C base A zero_le_one g
      (by linarith) (hLip.mono hTd) (fun t ht => hcosh t (hTd ht))
      (fun _ ht => hCrt hzero ht)).trans_lt ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hT.measure_lt_top
  refine ⟨O, hO, hxO, hfinite, fun K hKO hK δ hδ => ?_⟩
  let P : Set ℝ := Subtype.val '' (curveT ⁻¹' K)
  have hPc : IsCompact P := by
    have : CompactSpace T := isCompact_iff_compactSpace.mp hT
    exact (hK.isClosed.preimage hcT).isCompact.image continuous_subtype_val
  have hPT : P ⊆ T := by rintro _ ⟨t, _, rfl⟩; exact t.property
  have hKP : curve '' P = K := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ht
    · intro y hy
      obtain ⟨t, ht, hyCurve⟩ := hcover (hKO hy)
      exact ⟨t, ⟨⟨t, ht⟩, by simpa only [mem_preimage, curveT, hyCurve] using hy, rfl⟩, hyCurve⟩
  rw [← hKP]
  refine fermi_graph_compact_interface_tube Γ C hInv hc base A one_pos g hg hs hPc
    (B := 1 + η) (L := Real.toNNReal η) ?_ ?_ ?_ ?_ (by linarith) (by linarith) hδ ?_ ?_ ?_
  · rintro _ ⟨⟨r, t⟩, hrt, rfl⟩
    exact hCrt hrt.1 (hPT hrt.2)
  · rintro ⟨r, t⟩ hp ⟨r', t'⟩ hp' heq
    apply H.injective
    simp only [hH]
    apply hInj ((hH r t) ▸ (hU hp.1 (hPT hp.2)).1)
      ((hH r' t') ▸ (hU hp'.1 (hPT hp'.2)).1)
    exact heq
  · intro t ht r hr
    have hrC : r ∈ Icc (-s) s := ⟨hr.1.le, hr.2.le.trans hs.le⟩
    have he := (hgraph t (hTd (hPT ht)) r ((hRad r hrC).trans_lt hsR)).2
    rw [hval, hrel, hH] at he
    exact fun h => hr.2.not_gt (he.mp h)
  · intro t ht r hr
    have hrC : r ∈ Icc (-s) s := ⟨(neg_nonpos.mpr hs.le).trans hr.1.le, hr.2.le⟩
    have he := (hgraph t (hTd (hPT ht)) r ((hRad r hrC).trans_lt hsR)).2
    rw [hval, hrel, hH] at he
    exact he.mpr hr.1
  · exact hLip.mono (hPT.trans hTd)
  · exact fun t ht => hcosh t (hTd (hPT ht))
  · rw [Real.coe_toNNReal _ hη.le, one_mul, mul_one]
    dsimp [η]
    linarith

/-- The genuine interior regular-level interface has Hausdorff length
bounded by the relaxed relative perimeter of the superlevel region.
A countable exhaustion applies to any measurable portion of the level
where the aligned interior frames are available. -/
theorem aligned_regular_level_hausdorff_length_le_perimeter
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (base : C)
    (u : Space Γ C → ℝ) (r : ℝ)
    (hD : MeasurableSet {y | r < u y}) (hDfin : canonicalArea Γ C {y | r < u y} ≠ ⊤)
    {S : Set (Space Γ C)} (hS : MeasurableSet S)
    (hlevel : S ⊆ {y | u y = r})
    (hregular : ∀ x ∈ S, ∃ A : SL(2, ℝ),
      A • fermiPoint 0 0 ∈ interior C ∧ x = projection Γ C base (A • fermiPoint 0 0) ∧
        (let v := fun p : ℝ × ℝ => u (projection Γ C base (A • fermiPoint p.1 p.2))
         ContDiffAt ℝ 1 v (0, 0) ∧ 0 < fderiv ℝ v (0, 0) (1, 0) ∧
           fderiv ℝ v (0, 0) (0, 1) = 0)) :
    (Measure.hausdorffMeasure 1 : Measure (Space Γ C)) S ≤
      perimeter (canonicalArea Γ C) {y | r < u y} hD hDfin := by
  have : SigmaCompactSpace (Space Γ C) := (imageDomain_closed Γ C hInv hc).sigmaCompactSpace
  apply hausdorff_length_le_perimeter_of_locally_finite_transverse_tubes
    (canonicalArea Γ C) hD hDfin hS
  intro q hq x
  obtain ⟨A, hInterior, hx, hA⟩ := hregular (x : Space Γ C) x.property
  obtain ⟨O, hO, hxO, hfinite, hlocal⟩ :=
    exists_compact_interface_tube_neighborhood_of_aligned_regular_level Γ C hInv hc base
      u (x : Space Γ C) A hInterior hx hA hq
  have hxlevel : u (x : Space Γ C) = r := hlevel x.property
  refine ⟨O, hO, hxO, ?_, fun K hKsub hK δ hδ => ?_⟩
  · rw [hxlevel] at hfinite
    exact ne_top_of_le_ne_top hfinite (measure_mono (inter_subset_inter_left _ hlevel))
  · have hs : K ⊆ {y | u y = u (x : Space Γ C)} ∩ O := by
      rw [hxlevel]
      exact hKsub.trans (inter_subset_inter_left _ hlevel)
    simpa only [hxlevel] using hlocal K hs hK δ hδ

end WP.Spectral.RelativeGeodesic
