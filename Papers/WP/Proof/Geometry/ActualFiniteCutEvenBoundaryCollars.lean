import Papers.WP.Proof.Geometry.ActualCyclicTubeProduct

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.FiniteCut

open ConvexDomain PrimitiveAxisBridge Axial FreeLoops
open WP.Geometry.HyperbolicCollar
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "B" => boundary Γ C
local notation "K" => ConnectedComponents B
local notation "i" => boundaryComponentLift Δ F hs hd z hz
local notation "T" => (fun k : K => boundaryLineTrace Γ C
  (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z)
  (finiteCutBoundaryFrame Δ F hs hd z hz k))
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz
local notation "S" => finiteCutEvenComplete Δ hf F hs hd z hz
local notation "P" => finiteCutEvenIncludePoint Δ hf F hs hd z hz
local notation "E" => finiteCutEvenGroup Δ F z hz
local notation "ho" => finiteCutEvenBase Δ F z hz
local notation "hi" => pieceDomain_invariant Δ F z
local notation "hc" => pieceDomain_closed Δ F z
local notation "hconv" => pieceDomain_geodesicallyConvex Δ F z
local notation "hgeo" => pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz

def finiteCutBoundaryRawAxis (k : K) : PrimitiveAxis (DeckGroup Γ) univ :=
  cutLiftPrimitiveAxis Δ F hs hd z hz (i k).val.1.val (i k).val.1.property
    (i k).val.2 (i k).property

/-- Exactly the original raw boundary axis, with its original deck and least period promoted. -/
def finiteCutEvenBoundaryAxis (k : K) : PrimitiveAxis (DeckGroup E) univ :=
  promoteClosedCutAxis Γ C hi hc hconv hgeo z ho
    (finiteCutBoundaryRawAxis Δ F hs hd z hz k)

local notation "U" => finiteCutEvenBoundaryAxis Δ F hs hd z hz
local notation "a" => finiteCutBoundaryRawAxis Δ F hs hd z hz

theorem finiteCutEvenBoundaryAxis_data (k : K) :
    (U k).axis = cutLiftAxis Δ (i k).val.1.val (i k).val.2 ∧
      (U k).period = finiteCutBoundaryPeriod Δ F hs hd z hz k := ⟨rfl, rfl⟩

theorem finiteCutBoundaryRawAxis_frontier (k : K) (t : ℝ) : (a k).axis t ∈ frontier C := by
  apply (i k).property
  rw [← cutLiftAxis_range]
  exact mem_range_self t

/-- The whole original Q project and the whole original circle retain the same boundary points. -/
theorem finiteCutBoundaryAxis_circle_point (k : K) (t : ℝ) :
    (Q).project ((a k).axis t) =
      (finiteCutBoundaryCircle Δ F hs hd z hz k
        (t : AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k))).val.val := by
  apply Subtype.ext
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
    ((pieceDomain_closed Δ F z).frontier_subset
      (finiteCutBoundaryRawAxis_frontier Δ F hs hd z hz k t))]
  exact (finiteCutBoundaryCircle_parameter Δ F hs hd z hz k t).symm

/-- Every promoted boundary point uses the SAME P and original C-only projection triangle. -/
theorem finiteCutEvenBoundaryAxis_project (k : K) (t : ℝ) :
    OrbitSurface.projection E ((U k).axis t) = P ((Q).project ((a k).axis t)) := by
  exact (finiteCutEvenIncludePoint_project Δ hf F hs hd z hz _
    ((pieceDomain_closed Δ F z).frontier_subset
      (finiteCutBoundaryRawAxis_frontier Δ F hs hd z hz k t))).symm

/-- ENTIRE original physical component trace, with all boundary points retained. -/
theorem finiteCutEvenBoundaryAxis_trace (k : K) :
    OrbitSurface.projection E '' range (U k).axis = P '' (Subtype.val '' T k) := by
  apply Set.Subset.antisymm
  · rintro x ⟨v, ⟨t, rfl⟩, rfl⟩
    refine ⟨(Q).project ((a k).axis t), ?_,
      (finiteCutEvenBoundaryAxis_project Δ hf F hs hd z hz k t).symm⟩
    rw [finiteCutBoundaryAxis_circle_point Δ hf F hs hd z hz k t]
    exact ⟨(finiteCutBoundaryCircle Δ F hs hd z hz k (t : AddCircle _)).val,
      (finiteCutBoundaryCircle Δ F hs hd z hz k (t : AddCircle _)).property, rfl⟩
  · rintro x ⟨q, ⟨b, hb, rfl⟩, rfl⟩
    let θ := (finiteCutBoundaryCircle Δ F hs hd z hz k).symm ⟨b, hb⟩
    obtain ⟨t, ht⟩ := Quotient.exists_rep θ
    have hθ : finiteCutBoundaryCircle Δ F hs hd z hz k (t : AddCircle _) = ⟨b, hb⟩ := by
      change (t : AddCircle (finiteCutBoundaryPeriod Δ F hs hd z hz k)) = θ at ht
      rw [ht]
      exact (finiteCutBoundaryCircle Δ F hs hd z hz k).apply_symm_apply ⟨b, hb⟩
    refine ⟨(U k).axis t, mem_range_self t, ?_⟩
    rw [finiteCutEvenBoundaryAxis_project,
      finiteCutBoundaryAxis_circle_point Δ hf F hs hd z hz k t]
    exact congrArg P (congrArg (fun v : T k => v.val.val) hθ)

include hf in
/-- Distinct TRUE physical components give disjoint entire traces in canonical E. -/
theorem finiteCutEvenBoundaryAxis_disjoint :
    Pairwise (fun k l : K => Disjoint
      (OrbitSurface.projection E '' range (U k).axis)
      (OrbitSurface.projection E '' range (U l).axis)) := by
  intro k l hkl
  rw [finiteCutEvenBoundaryAxis_trace Δ hf F hs hd z hz k,
    finiteCutEvenBoundaryAxis_trace Δ hf F hs hd z hz l]
  apply Set.disjoint_left.mpr
  rintro x ⟨p, ⟨b, hb, rfl⟩, hpx⟩ ⟨q, ⟨c, hc', rfl⟩, hqx⟩
  have he : b = c := Subtype.ext
    ((finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective (hpx.trans hqx.symm))
  have hb' := (Set.ext_iff.mp (finiteCutBoundaryTrace_component Δ F hs hd z hz k) b).mp hb
  have hc' := (Set.ext_iff.mp (finiteCutBoundaryTrace_component Δ F hs hd z hz l) c).mp hc'
  exact hkl (hb'.symm.trans ((congrArg ConnectedComponents.mk he).trans hc'))

/-- The actual whole family exhausts precisely the original physical seam. -/
theorem finiteCutEvenBoundaryAxis_whole_seam :
    (⋃ k : K, OrbitSurface.projection E '' range (U k).axis) = P '' B := by
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨k, hk⟩
    rw [finiteCutEvenBoundaryAxis_trace Δ hf F hs hd z hz k] at hk
    rcases hk with ⟨q, ⟨b, _, rfl⟩, rfl⟩
    exact ⟨b.val, b.property, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    let b : B := ⟨q, hq⟩
    refine ⟨ConnectedComponents.mk b, ?_⟩
    rw [finiteCutEvenBoundaryAxis_trace Δ hf F hs hd z hz]
    refine ⟨q, ⟨b, ?_, rfl⟩, rfl⟩
    exact (Set.ext_iff.mp (finiteCutBoundaryTrace_component Δ F hs hd z hz
      (ConnectedComponents.mk b)) b).mpr rfl

/-- Original simple-cut fibers prove actual Γ boundary-axis simplicity, not a new assumption. -/
theorem finiteCutBoundaryRawAxis_injOn (k : K) :
    Set.InjOn (OrbitSurface.projection Γ ∘ (a k).axis) (Ico 0 (a k).period) := by
  intro s hs' t ht' he
  obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
  let ηΔ : Δ := ⟨η, pieceGroup_le Δ F z η.property⟩
  have heΔ := congrArg (OrbitSurface.projection Δ) hη
  change OrbitSurface.projection Δ ((ηΔ : SL(2, ℝ)) • (a k).axis s) =
    OrbitSurface.projection Δ ((a k).axis t) at heΔ
  have heΔ2 := (OrbitSurface.projection_smul Δ ηΔ ((a k).axis s)).symm.trans heΔ
  change OrbitSurface.projection Δ ((i k).val.2 •
    (Classes.representative Δ (i k).val.1.val).axis s) =
      OrbitSurface.projection Δ ((i k).val.2 •
        (Classes.representative Δ (i k).val.1.val).axis t) at heΔ2
  simp only [OrbitSurface.projection_smul] at heΔ2
  exact hs (i k).val.1.val (i k).val.1.property hs' ht' heΔ2

include hf in
/-- The SAME actual canonical E projected primitive boundary loop is simple. -/
theorem finiteCutEvenBoundaryAxis_simple (k : K) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    (primitiveLoop E (U k)).Simple := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  intro s hs' t ht' he
  let α : ℝ := (s : ℝ) * (U k).period
  let β : ℝ := (t : ℝ) * (U k).period
  have heE : OrbitSurface.projection E ((U k).axis α) =
      OrbitSurface.projection E ((U k).axis β) := he
  have heQ := (finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective
    ((finiteCutEvenBoundaryAxis_project Δ hf F hs hd z hz k α).symm.trans
      (heE.trans (finiteCutEvenBoundaryAxis_project Δ hf F hs hd z hz k β)))
  have heΓ := congrArg Subtype.val heQ
  change ((Q).project ((a k).axis α)).val = ((Q).project ((a k).axis β)).val at heΓ
  rw [finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
      ((pieceDomain_closed Δ F z).frontier_subset
      (finiteCutBoundaryRawAxis_frontier Δ F hs hd z hz k α)),
    finiteCutQuotientSurface_project_value Δ hf F hs hd z hz _
      ((pieceDomain_closed Δ F z).frontier_subset
      (finiteCutBoundaryRawAxis_frontier Δ F hs hd z hz k β))] at heΓ
  have hα : α ∈ Ico 0 (a k).period := by
    change (0 : ℝ) ≤ (s : ℝ) ∧ (s : ℝ) < 1 at hs'
    change 0 ≤ α ∧ α < (U k).period
    exact ⟨mul_nonneg hs'.1 (U k).period_pos.le,
      by simpa only [α, one_mul] using mul_lt_mul_of_pos_right hs'.2 (U k).period_pos⟩
  have hβ : β ∈ Ico 0 (a k).period := by
    change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) < 1 at ht'
    change 0 ≤ β ∧ β < (U k).period
    exact ⟨mul_nonneg ht'.1 (U k).period_pos.le,
      by simpa only [β, one_mul] using mul_lt_mul_of_pos_right ht'.2 (U k).period_pos⟩
  have hab := finiteCutBoundaryRawAxis_injOn Δ F hs hd z hz k hα hβ heΓ
  exact Subtype.ext (mul_right_cancel₀ (U k).period_pos.ne' hab)

/-- A TRUE global open collar family, whose exact zero locus is the SAME physical seam.
All cyclic/ambient instances, simple loops, disjointness and widths are supplied internally. -/
theorem exists_actual_finiteCut_even_boundary_collars :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∃ γ : K → E, ∃ hγ : ∀ k, 2 < |Matrix.trace (γ k : SL(2, ℝ)).val|,
      (∀ k, (U k).deck = deckEquiv E (γ k)) ∧
      letI : ∀ k, DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
        fun k => CyclicCoordinates.cyclic_discreteTopology (γ k) (hγ k)
      letI : ∀ k, IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
        fun k => CyclicCoordinates.cyclic_isCancelSMul (γ k) (hγ k)
      let W := fun k => Real.arsinh (1 / Real.sinh ((U k).period / 2))
      ∃ κ : (Σ k, CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k)) → (S).Point,
        IsOpenEmbedding κ ∧
        (∀ k p, κ ⟨k, p⟩ = cyclicInclusion E (γ k) p.val) ∧
        (∀ k, range (fun p => κ ⟨k, p⟩) =
          {x | infDist x (OrbitSurface.projection E '' range (U k).axis) < W k}) ∧
        κ '' {p | (((CyclicCoordinates.cyclicTubeProduct (γ p.1) (hγ p.1)
          (W p.1) p.2).1) : ℝ) = 0} = P '' B := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  let γ : K → E := fun k => (deckEquiv E).symm (U k).deck
  have hdeck (k : K) : (U k).deck = deckEquiv E (γ k) :=
    ((deckEquiv E).apply_symm_apply (U k).deck).symm
  have hγ (k : K) : 2 < |Matrix.trace (γ k : SL(2, ℝ)).val| :=
    representedAxis_hyperbolic E (U k) (γ k) (hdeck k)
  refine ⟨γ, hγ, hdeck, ?_⟩
  let (k : K) : DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
    CyclicCoordinates.cyclic_discreteTopology (γ k) (hγ k)
  let (k : K) : IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
    CyclicCoordinates.cyclic_isCancelSMul (γ k) (hγ k)
  let W := fun k => Real.arsinh (1 / Real.sinh ((U k).period / 2))
  let κ : (Σ k, CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k)) → (S).Point :=
    fun p => cyclicInclusion E (γ p.1) p.2.val
  have hκ (k : K) : IsOpenEmbedding (fun p => κ ⟨k, p⟩) := by
    change IsOpenEmbedding (fun p : CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k) =>
      cyclicInclusion E (γ k) p.val)
    have hw : W k = Real.arsinh (1 / Real.sinh (translationLength (γ k) / 2)) :=
      congrArg (fun r : ℝ => Real.arsinh (1 / Real.sinh (r / 2)))
        (representedAxis_period_eq E (U k) (γ k) (hdeck k))
    have hgeneral (w : ℝ)
        (he : w = Real.arsinh (1 / Real.sinh (translationLength (γ k) / 2))) :
        IsOpenEmbedding (fun p : CyclicCoordinates.cyclicTube (γ k) (hγ k) w =>
          cyclicInclusion E (γ k) p.val) := by
      subst w
      exact simple_lift_cyclic_collar_isOpenEmbedding E (primitiveLoop E (U k))
        (finiteCutEvenBoundaryAxis_simple Δ hf F hs hd z hz k) (primitiveLift E (U k))
        (fun _ => rfl) (γ k) (primitiveLift_endpoints E (U k)) (hγ k)
    exact hgeneral (W k) hw
  have hrange (k : K) : range (fun p => κ ⟨k, p⟩) =
      {x | infDist x (OrbitSurface.projection E '' range (U k).axis) < W k} := by
    change range (cyclicInclusion E (γ k) ∘ Subtype.val) = _
    rw [range_comp, Subtype.range_val, image_cyclicTube]
    rw [representedAxis_projected_trace_eq E (U k) (γ k) (hγ k) (hdeck k)]
  have hdisj : Pairwise (fun k l : K => Disjoint
      (range (fun p => κ ⟨k, p⟩)) (range (fun p => κ ⟨l, p⟩))) := by
    intro k l hkl
    rw [hrange k, hrange l]
    exact primitiveAxis_standard_collars_disjoint E (U k) (U l)
      (finiteCutEvenBoundaryAxis_simple Δ hf F hs hd z hz k)
      (finiteCutEvenBoundaryAxis_simple Δ hf F hs hd z hz l)
      (finiteCutEvenBoundaryAxis_disjoint Δ hf F hs hd z hz hkl)
  have hglobal : IsOpenEmbedding κ := by
    apply IsOpenEmbedding.of_continuous_injective_isOpenMap
    · exact continuous_sigma (fun k => (hκ k).continuous)
    · rintro ⟨k, p⟩ ⟨l, q⟩ he
      have hkl : k = l := by
        by_contra hn
        exact Set.disjoint_left.mp (hdisj hn) (mem_range_self p)
          (show κ ⟨k, p⟩ ∈ range (fun q => κ ⟨l, q⟩) from ⟨q, he.symm⟩)
      subst l
      exact congrArg (Sigma.mk k) ((hκ k).injective he)
    · exact isOpenMap_sigma.mpr (fun k => (hκ k).isOpenMap)
  refine ⟨κ, hglobal, fun _ _ => rfl, hrange, ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hz := (CyclicCoordinates.cyclicTubeProduct_zero_iff
      (γ p.1) (hγ p.1) (W p.1) p.2).mpr hp
    rcases hz with ⟨v, ⟨t, rfl⟩, hv⟩
    have hx : κ p ∈ OrbitSurface.projection E '' range (U p.1).axis := by
      rw [representedAxis_projected_trace_eq E (U p.1) (γ p.1) (hγ p.1) (hdeck p.1)]
      refine ⟨_, mem_range_self t, ?_⟩
      exact congrArg (cyclicInclusion E (γ p.1)) hv
    rw [← finiteCutEvenBoundaryAxis_whole_seam Δ hf F hs hd z hz]
    exact mem_iUnion.mpr ⟨p.1, hx⟩
  · intro hx
    rw [← finiteCutEvenBoundaryAxis_whole_seam Δ hf F hs hd z hz] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    rw [representedAxis_projected_trace_eq E (U k) (γ k) (hγ k) (hdeck k)] at hk
    rcases hk with ⟨v, ⟨t, rfl⟩, hv⟩
    have hw : 0 < W k := Real.arsinh_pos_iff.mpr
      (div_pos zero_lt_one (Real.sinh_pos_iff.mpr (div_pos (U k).period_pos (by norm_num))))
    let p : CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k) :=
      ⟨OrbitSurface.projection (Subgroup.zpowers (γ k : SL(2, ℝ)))
        (Classification.hyperbolicAxis (γ k) (hγ k) t), by
          change infDist _ _ < W k
          have hm : OrbitSurface.projection (Subgroup.zpowers (γ k : SL(2, ℝ)))
              (Classification.hyperbolicAxis (γ k) (hγ k) t) ∈
              OrbitSurface.projection (Subgroup.zpowers (γ k : SL(2, ℝ))) ''
                range (Classification.hyperbolicAxis (γ k) (hγ k)) :=
            ⟨_, mem_range_self t, rfl⟩
          rw [infDist_zero_of_mem hm]
          exact hw⟩
    refine ⟨⟨k, p⟩, ?_, hv⟩
    exact (CyclicCoordinates.cyclicTubeProduct_zero_iff (γ k) (hγ k) (W k) p).mp
      ⟨_, mem_range_self t, rfl⟩

/-- The SAME entire open collar family on the SAME original Metric.GlueSpace, with full triangle. -/
theorem exists_actual_finiteCut_double_boundary_collars (hB : (B).Nonempty) :
    letI := finiteCutEven_discrete Δ F hs hd z hz
    letI := finiteCutEven_free Δ F hs hd z hz
    ∃ γ : K → E, ∃ hγ : ∀ k, 2 < |Matrix.trace (γ k : SL(2, ℝ)).val|,
      letI : ∀ k, DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
        fun k => CyclicCoordinates.cyclic_discreteTopology (γ k) (hγ k)
      letI : ∀ k, IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
        fun k => CyclicCoordinates.cyclic_isCancelSMul (γ k) (hγ k)
      let W := fun k => Real.arsinh (1 / Real.sinh ((U k).period / 2))
      ∃ κ : (Σ k, CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k)) →
          finiteCutMetricDouble Δ F z hB,
        IsOpenEmbedding κ ∧
        κ '' {p | (((CyclicCoordinates.cyclicTubeProduct (γ p.1) (hγ p.1)
          (W p.1) p.2).1) : ℝ) = 0} = finiteCutDoubleLeft Δ F z hB '' B ∧
        ∃ e : finiteCutMetricDouble Δ F z hB ≃ᵢ (S).Point,
          ∀ p, e (κ p) = cyclicInclusion E (γ p.1) p.2.val := by
  let := finiteCutEven_discrete Δ F hs hd z hz
  let := finiteCutEven_free Δ F hs hd z hz
  obtain ⟨γ, hγ, _hdeck, κ, hκ, hmap, _hrange, hzero⟩ :=
    exists_actual_finiteCut_even_boundary_collars Δ hf F hs hd z hz
  refine ⟨γ, hγ, ?_⟩
  let (k : K) : DiscreteTopology (Subgroup.zpowers (γ k : SL(2, ℝ))) :=
    CyclicCoordinates.cyclic_discreteTopology (γ k) (hγ k)
  let (k : K) : IsCancelSMul (Subgroup.zpowers (γ k : SL(2, ℝ))) ℍ :=
    CyclicCoordinates.cyclic_isCancelSMul (γ k) (hγ k)
  let W := fun k => Real.arsinh (1 / Real.sinh ((U k).period / 2))
  let Z : Set (Σ k, CyclicCoordinates.cyclicTube (γ k) (hγ k) (W k)) :=
    {p | (((CyclicCoordinates.cyclicTubeProduct (γ p.1) (hγ p.1) (W p.1) p.2).1) : ℝ) = 0}
  let : Nonempty B := hB.to_subtype
  obtain ⟨w⟩ := exists_wall_of_boundary_nonempty Γ C hi hgeo hB
  let e : finiteCutMetricDouble Δ F z hB ≃ᵢ (S).Point :=
    wallDoubleEquiv Γ C z ho hi hc hconv hgeo w
  have hleft (q : (Q).Point) : e (finiteCutDoubleLeft Δ F z hB q) = P q :=
    (wallDoubleMap_sides Γ C z ho hi hc hconv hgeo w).1 q
  have heP : (fun q => e.symm (P q)) = finiteCutDoubleLeft Δ F z hB := by
    funext q
    rw [← hleft q, e.symm_apply_apply]
  refine ⟨fun p => e.symm (κ p), e.symm.toHomeomorph.isOpenEmbedding.comp hκ, ?_, e, ?_⟩
  · change (e.symm ∘ κ) '' Z = finiteCutDoubleLeft Δ F z hB '' B
    calc
      (e.symm ∘ κ) '' Z = e.symm '' (κ '' Z) := by rw [image_image]; rfl
      _ = e.symm '' (P '' B) := congrArg (fun t => e.symm '' t) hzero
      _ = finiteCutDoubleLeft Δ F z hB '' B := by
        rw [image_image]
        exact congrArg (fun f => f '' B) heP
  · intro p
    exact (e.apply_symm_apply (κ p)).trans (hmap p.1 p.2)

/-- The empty component family uses the SAME whole original point map, without selecting a wall. -/
theorem finiteCutEvenBoundaryCollars_empty (hB : B = ∅) :
    IsEmpty K ∧ Function.Bijective P ∧
      finiteCutBettiEuler Δ hf F hs hd z hz = finiteCutEvenBettiEuler Δ hf F hs hd z hz := by
  have he : IsEmpty B := by rw [hB]; infer_instance
  exact ⟨ConnectedComponents.isEmpty_iff_isEmpty.mpr he,
    ⟨(finiteCutEvenIncludePoint_isometry Δ hf F hs hd z hz).injective,
      (finiteCutEven_empty_joint Δ hf F hs hd z hz hB).2.2⟩,
    finiteCutEvenEmpty_euler Δ hf F hs hd z hz hB⟩

end WP.Geometry.HyperbolicModel.FiniteCut
