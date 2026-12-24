import Papers.WP.Proof.Topology.ActualFiniteChainRegluing

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology Pointwise ENNReal
open Set Metric _root_.Topology Relation

namespace WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing

open PrimitiveAxisBridge Axial ConvexDomain GlobalFactory IntrinsicBoundary RegionCompletion
open MarkedCut OppositeRegluing
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "z" a:max => GlobalFactory.lift Δ F (Equiv.symm α a)
local notation "Γ" a:max => groupAt Δ F (Equiv.symm α a)
local notation "C" a:max => pieceDomain Δ F (GlobalFactory.lift Δ F (Equiv.symm α a))
local notation "P" a:max => pieceAt Δ κ hi hs hd hf β a
local notation "X" => Pieces Δ κ hi hs hd hf β
local notation "R" => PairStep Δ κ hi hs hd hf β
local notation "p" => ambientPoint Δ κ hi hs hd hf β

/-- A chosen representative in the original Sigma, used only as a finite-walk endpoint. -/
def pointOver (x : ℍ) : X :=
  Classical.choose (ambientPoint_surjective Δ κ hi hs hd hf β (OrbitSurface.projection Δ x))

theorem pointOver_ambient (x : ℍ) : p (pointOver Δ κ hi hs hd hf β x) =
    OrbitSurface.projection Δ x :=
  Classical.choose_spec (ambientPoint_surjective Δ κ hi hs hd hf β (OrbitSurface.projection Δ x))

theorem zero_walk_of_ambient {x y : X} (he : p x = p y) :
    Walk Δ κ hi hs hd hf β x y 0 :=
  eqvGen_zero_walk Δ κ hi hs hd hf β (same_ambient_eqvGen Δ κ hi hs hd hf β x y he)

/-- The existing factory transporter lands in its actual numbered chosen piece. -/
theorem factory_metric_chart (w : ℍ) (hw : w ∈ cutOpen Δ F) :
    ∃ a : Fin (D).components,
    ∃ E : Space (pieceGroup Δ F w) (pieceDomain Δ F w) ≃ᵢ (P a).model.surface.Point,
      ∀ u, p ⟨a, E u⟩ = closedPieceAmbientMap Δ F w u := by
  let b := factoryVertex Δ F w hw
  obtain ⟨a, ha⟩ := (Equiv.symm α).surjective b
  have hpack : ∃ E : Space (pieceGroup Δ F w) (pieceDomain Δ F w) ≃ᵢ
      Space (groupAt Δ F b) (pieceDomain Δ F (GlobalFactory.lift Δ F b)),
      ∀ u, closedPieceAmbientMap Δ F (GlobalFactory.lift Δ F b) (E u) =
        closedPieceAmbientMap Δ F w u :=
    ⟨factoryPointTransport Δ F w hw, factoryPointTransport_ambient Δ F w hw⟩
  rw [← ha] at hpack
  obtain ⟨E, hE⟩ := hpack
  exact ⟨a, E, hE⟩

/-- A single genuine closed lift supplies a within-piece finite walk after exact normalization. -/
theorem walk_closed_piece (w : ℍ) (hw : w ∈ cutOpen Δ F) (x y : ℍ)
    (hx : x ∈ pieceDomain Δ F w) (hy : y ∈ pieceDomain Δ F w) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
      (pointOver Δ κ hi hs hd hf β x) (pointOver Δ κ hi hs hd hf β y) r ∧ r ≤ edist x y := by
  obtain ⟨a, E, hE⟩ := factory_metric_chart Δ κ hi hs hd hf β w hw
  let u := restrictedProjection (pieceGroup Δ F w) (pieceDomain Δ F w) ⟨x, hx⟩
  let v := restrictedProjection (pieceGroup Δ F w) (pieceDomain Δ F w) ⟨y, hy⟩
  have hxE : p (pointOver Δ κ hi hs hd hf β x) = p ⟨a, E u⟩ := by
    rw [pointOver_ambient, hE]
    rfl
  have hyE : p ⟨a, E v⟩ = p (pointOver Δ κ hi hs hd hf β y) := by
    rw [pointOver_ambient, hE]
    rfl
  refine ⟨edist (E u) (E v), ?_, ?_⟩
  · have h := Walk.append
      (Walk.append (zero_walk_of_ambient Δ κ hi hs hd hf β hxE) (Walk.within a (E u) (E v)))
      (zero_walk_of_ambient Δ κ hi hs hd hf β hyE)
    simpa only [zero_add, add_zero] using h
  · rw [E.isometry.edist_eq]
    change edist (OrbitSurface.projection (pieceGroup Δ F w) x)
      (OrbitSurface.projection (pieceGroup Δ F w) y) ≤ edist x y
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (OrbitSurface.dist_projection_le _ x y)

omit [DiscreteTopology Δ] [IsCancelSMul Δ ℍ] in
/-- A whole open parameter interval avoiding every cut lies in one actual component;
continuity retains both endpoints in its original closed domain. -/
theorem interval_in_closed_piece (g : ℝ → ℍ) (hg : Continuous g) (s t : ℝ) (hst : s < t)
    (havoid : ∀ u ∈ Ioo s t, g u ∈ cutOpen Δ F) :
    ∃ w : ℍ, w ∈ cutOpen Δ F ∧ g '' Icc s t ⊆ pieceDomain Δ F w := by
  let m := (s + t) / 2
  have hm : m ∈ Ioo s t := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hpre : IsPreconnected (g '' Ioo s t) := isPreconnected_Ioo.image g hg.continuousOn
  have hsub : g '' Ioo s t ⊆ cutComponent Δ F (g m) :=
    hpre.subset_connectedComponentIn ⟨m, hm, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact havoid u hu)
  refine ⟨g m, havoid m hm, ?_⟩
  have hcl : g '' Icc s t ⊆ closure (g '' Ioo s t) := by
    rw [← closure_Ioo hst.ne]
    exact image_closure_subset_closure_image hg
  exact hcl.trans (closure_mono hsub)

omit [DiscreteTopology Δ] in
/-- Distinct full cut lines meet one genuine normalized geodesic at at most one parameter. -/
theorem cut_parameters_subsingleton (S : SL(2, ℝ)) (c : Classes.Primitive Δ) (γ : Δ)
    (hne : range (conjugateAxis S) ≠ axisLift Δ c γ) :
    Set.Subsingleton {t : ℝ | conjugateAxis S t ∈ axisLift Δ c γ} := by
  intro s hs' t ht'
  by_contra hst
  apply hne
  rw [axisLift_eq_normalized] at hs' ht' ⊢
  exact geodesicLine_eq_of_subset _ _ (geodesicLine_subset_of_two_points _ _ hst hs' ht')

/-- On a compact geodesic segment, the noncoincident cut parameters are really finite.
The finite index is the original family of distinct full line sets, not deck labels. -/
theorem finite_cut_parameters (S : SL(2, ℝ)) (s t : ℝ)
    (hne : ∀ c ∈ F, ∀ γ : Δ, range (conjugateAxis S) ≠ axisLift Δ c γ) :
    {u : ℝ | u ∈ Icc s t ∧ conjugateAxis S u ∈ upstairsCut Δ F}.Finite := by
  let g := conjugateAxis S
  let K := g '' Icc s t
  have hK : IsCompact K := isCompact_Icc.image (isometry_conjugateAxis S).continuous
  let T := {L : Set ℍ | L ∈ liftLines Δ F ∧ (L ∩ K).Nonempty}
  have hT : T.Finite := finite_lifts_meeting_compact Δ F K hK
  have hpart (L : Set ℍ) (hL : L ∈ T) : {u : ℝ | u ∈ Icc s t ∧ g u ∈ L}.Finite := by
    obtain ⟨c, hc, γ, rfl⟩ := hL.1
    apply Set.Subsingleton.finite
    intro u hu v hv
    exact cut_parameters_subsingleton Δ S c γ (hne c hc γ) hu.2 hv.2
  apply (hT.biUnion hpart).subset
  rintro u ⟨hu, hcut⟩
  rw [upstairsCut_eq_orbit_union] at hcut
  obtain ⟨c, hc⟩ := mem_iUnion.mp hcut
  obtain ⟨γ, hγ⟩ := mem_iUnion.mp hc
  exact mem_iUnion.mpr ⟨axisLift Δ c.val γ, mem_iUnion.mpr
    ⟨⟨⟨c.val, c.property, γ, rfl⟩, g u, hγ, u, hu, rfl⟩, hu, hγ⟩⟩

/-- A cut-free open interval supplies one actual within-piece leg with both endpoints. -/
theorem walk_uncut_interval (S : SL(2, ℝ)) (s t : ℝ) (hst : s < t)
    (havoid : ∀ u ∈ Ioo s t, conjugateAxis S u ∈ cutOpen Δ F) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S s))
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S t)) r ∧ r ≤ ENNReal.ofReal (t - s) := by
  obtain ⟨w, hw, hC⟩ := interval_in_closed_piece Δ κ (conjugateAxis S)
    (isometry_conjugateAxis S).continuous s t hst havoid
  obtain ⟨r, hr, hle⟩ := walk_closed_piece Δ κ hi hs hd hf β w hw _ _
    (hC ⟨s, ⟨le_rfl, hst.le⟩, rfl⟩) (hC ⟨t, ⟨hst.le, le_rfl⟩, rfl⟩)
  refine ⟨r, hr, hle.trans_eq ?_⟩
  rw [edist_dist, (isometry_conjugateAxis S).dist_eq, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr hst.le), neg_sub]

/-- Finite exceptional parameters are split by finite induction, preserving the full walk.
This uses no transversality and retains cut contacts at both outer endpoints. -/
theorem walk_noncoincident_interval (S : SL(2, ℝ)) (s t : ℝ) (hst : s ≤ t)
    (hne : ∀ c ∈ F, ∀ γ : Δ, range (conjugateAxis S) ≠ axisLift Δ c γ) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S s))
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S t)) r ∧ r ≤ ENNReal.ofReal (t - s) := by
  classical
  have hrec (E : Finset ℝ) : ∀ a b : ℝ, a ≤ b →
      (∀ u ∈ Ioo a b, conjugateAxis S u ∈ upstairsCut Δ F → u ∈ E) →
      ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
        (pointOver Δ κ hi hs hd hf β (conjugateAxis S a))
        (pointOver Δ κ hi hs hd hf β (conjugateAxis S b)) r ∧ r ≤ ENNReal.ofReal (b - a) := by
    induction E using Finset.induction_on with
    | empty =>
      intro a b hab hE
      rcases eq_or_lt_of_le hab with he | hlt
      · subst b
        exact ⟨0, Walk.nil _, by simp⟩
      · apply walk_uncut_interval Δ κ hi hs hd hf β S a b hlt
        intro u hu hcut
        exact Finset.notMem_empty u (hE u hu hcut)
    | @insert c E hc ih =>
      intro a b hab hE
      by_cases hci : c ∈ Ioo a b
      · obtain ⟨r, hr, hrle⟩ := ih a c hci.1.le (by
          intro u hu hcut
          exact (Finset.mem_insert.mp (hE u ⟨hu.1, hu.2.trans hci.2⟩ hcut)).resolve_left
            (ne_of_lt hu.2))
        obtain ⟨v, hv, hvle⟩ := ih c b hci.2.le (by
          intro u hu hcut
          exact (Finset.mem_insert.mp (hE u ⟨hci.1.trans hu.1, hu.2⟩ hcut)).resolve_left
            (ne_of_gt hu.1))
        refine ⟨r + v, Walk.append hr hv, (add_le_add hrle hvle).trans_eq ?_⟩
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hci.1.le) (sub_nonneg.mpr hci.2.le)]
        congr 1
        ring
      · apply ih a b hab
        intro u hu hcut
        exact (Finset.mem_insert.mp (hE u hu hcut)).resolve_left (by
          intro he
          exact hci (he ▸ hu))
  let E := (finite_cut_parameters Δ κ S s t hne).toFinset
  apply hrec E s t hst
  intro u hu hcut
  exact (finite_cut_parameters Δ κ S s t hne).mem_toFinset.mpr ⟨⟨hu.1.le, hu.2.le⟩, hcut⟩

include hs hd in
/-- A coincident full cut line is contained in one actual adjacent closed domain.
It is not treated as a finite set of transverse intersections. -/
theorem coincident_line_in_piece (S : SL(2, ℝ)) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (γ : Δ) (he : range (conjugateAxis S) = axisLift Δ c γ) :
    ∃ w : ℍ, w ∈ cutOpen Δ F ∧ range (conjugateAxis S) ⊆ pieceDomain Δ F w := by
  obtain ⟨q, hq, _, hL⟩ := exists_adjacent_signed_chamber Δ F hS hD c hc true
  refine ⟨γ • q, (cutOpen_invariant Δ F γ q).mpr hq, ?_⟩
  intro x hx
  rw [he] at hx
  obtain ⟨u, hu⟩ := (mem_axisLift Δ c γ x).mp hx
  rw [← translated_domain Δ F F q (γ • q) γ (image_cutComponent Δ F γ q hq)]
  refine ⟨(Classes.representative Δ c).axis u, ?_, hu⟩
  apply (pieceDomain_closed Δ F q).frontier_subset
  apply hL
  exact (mem_axisLift Δ c 1 _).mpr ⟨u, by simp⟩

/-- Every normalized geodesic segment gives a genuine finite walk of no greater length. -/
theorem walk_line (S : SL(2, ℝ)) (s t : ℝ) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S s))
      (pointOver Δ κ hi hs hd hf β (conjugateAxis S t)) r ∧
        r ≤ edist (conjugateAxis S s) (conjugateAxis S t) := by
  classical
  by_cases hco : ∃ c ∈ F, ∃ γ : Δ, range (conjugateAxis S) = axisLift Δ c γ
  · obtain ⟨c, hc, γ, he⟩ := hco
    obtain ⟨w, hw, hC⟩ := coincident_line_in_piece Δ κ hs hd S c hc γ he
    exact walk_closed_piece Δ κ hi hs hd hf β w hw _ _
      (hC (mem_range_self s)) (hC (mem_range_self t))
  · have hne : ∀ c ∈ F, ∀ γ : Δ, range (conjugateAxis S) ≠ axisLift Δ c γ := by
      intro c hc γ he
      exact hco ⟨c, hc, γ, he⟩
    rcases le_total s t with hst | hts
    · obtain ⟨r, hr, hle⟩ := walk_noncoincident_interval Δ κ hi hs hd hf β S s t hst hne
      refine ⟨r, hr, hle.trans_eq ?_⟩
      rw [edist_dist, (isometry_conjugateAxis S).dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    · obtain ⟨r, hr, hle⟩ := walk_noncoincident_interval Δ κ hi hs hd hf β S t s hts hne
      refine ⟨r, Walk.reverse hr, hle.trans_eq ?_⟩
      rw [edist_dist, (isometry_conjugateAxis S).dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hts)]

/-- Arbitrary upstairs endpoints use an actual SL normalization, including coincident points. -/
theorem walk_upstairs (x y : ℍ) :
    ∃ r : ℝ≥0∞, Walk Δ κ hi hs hd hf β
      (pointOver Δ κ hi hs hd hf β x) (pointOver Δ κ hi hs hd hf β y) r ∧ r ≤ edist x y := by
  obtain ⟨A, hx, hy⟩ := WP.Geometry.HyperbolicGaussBonnet.canonical_exists_pair_vertical x y
  obtain ⟨s, hs'⟩ := (HyperbolicCollar.mem_range_axis_iff (A • x)).mpr hx
  obtain ⟨t, ht'⟩ := (HyperbolicCollar.mem_range_axis_iff (A • y)).mpr hy
  have hsx : conjugateAxis A⁻¹ s = x := by
    change A⁻¹ • Axial.axis s = x
    rw [hs', inv_smul_smul]
  have hty : conjugateAxis A⁻¹ t = y := by
    change A⁻¹ • Axial.axis t = y
    rw [ht', inv_smul_smul]
  simpa only [hsx, hty] using walk_line Δ κ hi hs hd hf β A⁻¹ s t

end WP.Geometry.HyperbolicModel.FiniteCut.MetricRegluing
