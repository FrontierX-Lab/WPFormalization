import Papers.WP.Proof.Topology.ActualFiniteCutPhysicalPrimitiveBoundary

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary

open PrimitiveAxisBridge ConvexDomain Axial Axial.Periods Axial.PrimitiveRoots FreeLoops OriginalBD
open Axial.Classification Axial.Uniqueness
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry

/-- Conjugacy/inverse gives a real all-parameter diagram, including orientation reversal. -/
theorem projectedAxes_parameter_map (Γ₀ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ₀ ℍ]
    (u v : PrimitiveAxis (DeckGroup Γ₀) univ) (hrel : conjugateOrInverse u.deck v.deck) :
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      OrbitSurface.projection Γ₀ (u.axis t) =
        OrbitSurface.projection Γ₀ (v.axis (if reverse then phase - t else phase + t)) := by
  let g := (deckEquiv Γ₀).symm u.deck
  let k := (deckEquiv Γ₀).symm v.deck
  have hg (t : ℝ) : (g : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [show u.deck = deckEquiv Γ₀ g from
      ((deckEquiv Γ₀).apply_symm_apply u.deck).symm, deckEquiv_apply] using u.translates t
  have hk (t : ℝ) : (k : SL(2, ℝ)) • v.axis t = v.axis (t + v.period) := by
    simpa only [show v.deck = deckEquiv Γ₀ k from
      ((deckEquiv Γ₀).apply_symm_apply v.deck).symm, deckEquiv_apply] using v.translates t
  obtain ⟨c, hc | hc⟩ := conjugateOrInverse_pullback Γ₀ hrel
  · have hc' : (k : SL(2, ℝ)) = (c : SL(2, ℝ)) * g * (c : SL(2, ℝ))⁻¹ :=
      congrArg Subtype.val hc
    have hca := (isometry_smul ℍ (c : SL(2, ℝ))).comp u.isometry
    have ht (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis t) =
        (c : SL(2, ℝ)) • u.axis (t + u.period) := by
      rw [hc', mul_smul, mul_smul, inv_smul_smul, hg]
    obtain ⟨s, hs⟩ := axes_eq_shift k _ v.axis hca v.isometry u.period v.period
      u.period_pos v.period_pos ht hk
    refine ⟨-s, false, fun t => ?_⟩
    change OrbitSurface.projection Γ₀ (u.axis t) = OrbitSurface.projection Γ₀ (v.axis (-s + t))
    rw [hs]
    dsimp only [Function.comp_apply]
    exact (congrArg (fun r : ℝ => OrbitSurface.projection Γ₀ (u.axis r))
      (by ring : t = -s + t + s)).trans (OrbitSurface.projection_smul Γ₀ c _).symm
  · have hc' : (k : SL(2, ℝ)) = (c : SL(2, ℝ)) * (g : SL(2, ℝ))⁻¹ *
        (c : SL(2, ℝ))⁻¹ := congrArg Subtype.val hc
    have hneg : Isometry (fun t : ℝ => -t) :=
      Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg])
    have hca := (isometry_smul ℍ (c : SL(2, ℝ))).comp (u.isometry.comp hneg)
    have ht (t : ℝ) : (k : SL(2, ℝ)) • ((c : SL(2, ℝ)) • u.axis (-t)) =
        (c : SL(2, ℝ)) • u.axis (-(t + u.period)) := by
      rw [hc', mul_smul, mul_smul, inv_smul_smul, inverse_axis_translates g u.axis u.period hg]
    obtain ⟨s, hs⟩ := axes_eq_shift k _ v.axis hca v.isometry u.period v.period
      u.period_pos v.period_pos ht hk
    refine ⟨-s, true, fun t => ?_⟩
    change OrbitSurface.projection Γ₀ (u.axis t) = OrbitSurface.projection Γ₀ (v.axis (-s - t))
    rw [hs]
    dsimp only [Function.comp_apply]
    exact (congrArg (fun r : ℝ => OrbitSurface.projection Γ₀ (u.axis r))
      (by ring : t = -(-s - t + s))).trans (OrbitSurface.projection_smul Γ₀ c _).symm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z

include hz hs hd in
/-- Every ambient element preserving a primitive axis in C preserves its actual physical side. -/
theorem axis_stabilizer_mem (u : PrimitiveAxis (DeckGroup Γ) univ) (η : Δ)
    (hpres : ∀ t : ℝ, (η : SL(2, ℝ)) • u.axis t ∈ range u.axis) :
    η ∈ pieceStabilizer Δ F z := by
  have hsub := primitiveAxis_range_subset Γ C (pieceDomain_invariant Δ F z)
    (pieceDomain_closed Δ F z) (pieceDomain_geodesicallyConvex Δ F z)
    ((pieceDomain_interior_nonempty Δ F z hz).mono interior_subset) u
  rcases isometric_axis_interior_or_frontier C (pieceDomain_closed Δ F z)
      (pieceDomain_geodesicallyConvex Δ F z) u.axis u.isometry hsub with hi | hb
  · rw [pieceDomain_interior_eq_component Δ F z hz] at hi
    exact mem_pieceStabilizer_of_point Δ F z η (u.axis 0) (hi (mem_range_self 0))
      (hi (hpres 0))
  · have hx := pieceDomain_frontier_subset_cut Δ F z hz (hb (mem_range_self 0))
    obtain ⟨L, hL⟩ := mem_iUnion.mp ((upstairsCut_eq_union Δ F).subset hx)
    obtain ⟨hLF, hxL⟩ := mem_iUnion.mp hL
    obtain ⟨c, hc, γ, rfl⟩ := hLF
    have hline := cut_lift_whole_frontier Δ F hs hd z hz c hc γ (u.axis 0) hxL
      (hb (mem_range_self 0))
    let g := (deckEquiv Γ).symm u.deck
    have hdeck : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
    have hg := representedAxis_hyperbolic Γ u g hdeck
    let P := conjugator g hg
    have hr : range u.axis = range (conjugateAxis P) :=
      representedAxis_range_eq Γ u g hg hdeck
    have hP : range (conjugateAxis P) ⊆ frontier C := hr ▸ hb
    have hQ : range (conjugateAxis (liftFrame Δ c γ)) ⊆ frontier C :=
      (axisLift_eq_normalized Δ c γ) ▸ hline
    have he := boundaryLine_eq_of_meet C
      (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz) P (liftFrame Δ c γ) hP hQ
      ⟨u.axis 0, hr ▸ mem_range_self 0, (axisLift_eq_normalized Δ c γ) ▸ hxL⟩
    apply boundary_line_stabilizer_mem_pieceStabilizer Δ F hs hd z hz c hc γ η hline
    intro t
    have hm : conjugateAxis (liftFrame Δ c γ) t ∈ range u.axis :=
      hr.symm ▸ he.symm ▸ mem_range_self t
    obtain ⟨s, hs'⟩ := hm
    rw [← hs']
    exact he ▸ hr ▸ hpres s

include hz hs hd in
/-- Root closure is proved for all actual axes, including the physical-boundary branch. -/
def promoteCutAxis (u : PrimitiveAxis (DeckGroup Γ) univ) : PrimitiveAxis (DeckGroup Δ) univ := by
  let g : Γ := (deckEquiv Γ).symm u.deck
  let gΔ : Δ := ⟨g, pieceGroup_le Δ F z g.property⟩
  have hd' : u.deck = deckEquiv Γ g := ((deckEquiv Γ).apply_symm_apply u.deck).symm
  have ht (t : ℝ) : (gΔ : SL(2, ℝ)) • u.axis t = u.axis (t + u.period) := by
    simpa only [hd', deckEquiv_apply] using u.translates t
  refine { deck := deckEquiv Δ gΔ
           axis := u.axis
           isometry := u.isometry
           period := u.period
           period_pos := u.period_pos
           translates := ?_
           in_domain := fun _ => mem_univ _
           primitive := ?_ }
  · intro t
    rw [deckEquiv_apply]
    exact ht t
  · intro δ m hm he
    let η : Δ := (deckEquiv Δ).symm δ
    have hr : η ^ m = gΔ := by
      have hh := congrArg (deckEquiv Δ).symm he
      simpa only [map_pow, MulEquiv.symm_apply_apply] using hh
    have hcomm : Commute η gΔ := by rw [← hr]; exact Commute.self_pow η m
    obtain ⟨s, hs'⟩ := exists_shift_of_commute Δ gΔ η u.axis u.isometry u.period
      u.period_pos ht hcomm
    have hmem := axis_stabilizer_mem Δ F z hz hs hd u η
      (fun t => (hs' t).symm ▸ mem_range_self (t + s))
    let ηΓ : Γ := ⟨η, Subgroup.mem_map.mpr ⟨η, hmem, rfl⟩⟩
    apply u.primitive (deckEquiv Γ ηΓ) m hm
    rw [← map_pow, hd']
    apply congrArg (deckEquiv Γ)
    exact Subtype.ext (congrArg (fun d : Δ => (d : SL(2, ℝ))) hr)

def ambientDeck : DeckGroup Γ →* DeckGroup Δ :=
  (deckEquiv Δ).toMonoidHom.comp
    ((Subgroup.inclusion (pieceGroup_le Δ F z)).comp (deckEquiv Γ).symm.toMonoidHom)

theorem promoteCutAxis_deck (u : PrimitiveAxis (DeckGroup Γ) univ) :
    (promoteCutAxis Δ F z hz hs hd u).deck = ambientDeck Δ F z u.deck := rfl

theorem promoteCutAxis_class_congr (u v : PrimitiveAxis (DeckGroup Γ) univ)
    (he : Classes.classOf Γ u = Classes.classOf Γ v) :
    Classes.classOf Δ (promoteCutAxis Δ F z hz hs hd u) =
      Classes.classOf Δ (promoteCutAxis Δ F z hz hs hd v) := by
  apply (Classes.class_eq_iff Δ _ _).mpr
  obtain ⟨b, hb | hb⟩ := (Classes.class_eq_iff Γ u v).mp he
  · refine ⟨ambientDeck Δ F z b, Or.inl ?_⟩
    simp only [promoteCutAxis_deck, hb, map_mul, map_inv]
  · refine ⟨ambientDeck Δ F z b, Or.inr ?_⟩
    simp only [promoteCutAxis_deck, hb, map_mul, map_inv]

def ambientPrimitiveImage (c : Classes.Primitive Γ) : Classes.Primitive Δ :=
  Classes.classOf Δ (promoteCutAxis Δ F z hz hs hd (Classes.representative Γ c))

theorem ambientPrimitiveImage_class (u : PrimitiveAxis (DeckGroup Γ) univ) :
    ambientPrimitiveImage Δ F z hz hs hd (Classes.classOf Γ u) =
      Classes.classOf Δ (promoteCutAxis Δ F z hz hs hd u) :=
  promoteCutAxis_class_congr Δ F z hz hs hd _ _ (Classes.class_representative Γ _)

theorem ambientPrimitiveImage_length (c : Classes.Primitive Γ) :
    Classes.length Δ (ambientPrimitiveImage Δ F z hz hs hd c) = Classes.length Γ c :=
  Classes.length_classOf Δ _

theorem ambientPrimitiveImage_interior (c : InteriorCutPrimitive Δ F z) :
    ambientPrimitiveImage Δ F z hz hs hd c.val = interiorCutPrimitiveImage Δ F z hz c := rfl

theorem ambientPrimitiveImage_interior_injective :
    Function.Injective (fun c : InteriorCutPrimitive Δ F z =>
      ambientPrimitiveImage Δ F z hz hs hd c.val) :=
  interiorCutPrimitiveImage_injective Δ F z hz

theorem ambientPrimitiveImage_boundary (i : BoundaryCutLift Δ F z) :
    ambientPrimitiveImage Δ F z hz hs hd (liftBoundaryClass Δ F z hz hs hd i).val =
      i.val.1.val := by
  rw [show (liftBoundaryClass Δ F z hz hs hd i).val = Classes.classOf Γ
    (cutLiftPrimitiveAxis Δ F hs hd z hz i.val.1.val i.val.1.property i.val.2 i.property)
      from rfl, ambientPrimitiveImage_class]
  conv_rhs => rw [← Classes.class_representative Δ i.val.1.val]
  apply (Classes.class_eq_iff Δ _ _).mpr
  apply Classes.relation_symm
  refine ⟨deckEquiv Δ i.val.2, Or.inl ?_⟩
  simp only [promoteCutAxis, cutLiftPrimitiveAxis, MulEquiv.symm_apply_apply]
  change deckEquiv Δ (cutLiftGenerator Δ i.val.1.val i.val.2) = _
  simp only [cutLiftGenerator, map_mul, map_inv, MulEquiv.apply_symm_apply]

variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "SΔ" => CompleteFiniteType.completeBorderedGeometry Δ hf

theorem ambientPrimitiveImage_trace (c : (B).curves.Primitive) :
    closedPieceAmbientMap Δ F z '' (B).curves.trace c =
      (SΔ).curves.trace (ambientPrimitiveImage Δ F z hz hs hd c) := by
  change closedPieceAmbientMap Δ F z '' finiteCutTrace Δ hf F hs hd z hz c =
    Classes.trace Δ (ambientPrimitiveImage Δ F z hz hs hd c)
  rw [finiteCutTrace_ambient]
  exact (Classes.trace_classOf Δ
    (promoteCutAxis Δ F z hz hs hd (Classes.representative Γ c))).symm

theorem ambientPrimitiveImage_axis_map (c : (B).curves.Primitive) :
    ∃ phase : ℝ, ∃ reverse : Bool, ∀ t : ℝ,
      closedPieceAmbientMap Δ F z (curveParam B c t) =
        curveParam SΔ (ambientPrimitiveImage Δ F z hz hs hd c)
          (if reverse then phase - t else phase + t) := by
  let u := promoteCutAxis Δ F z hz hs hd (Classes.representative Γ c)
  obtain ⟨phase, reverse, he⟩ := projectedAxes_parameter_map Δ u
    (Classes.representative Δ (Classes.classOf Δ u))
    (Classes.relation_symm Δ
      ((Classes.class_eq_iff Δ _ _).mp (Classes.class_representative Δ _)))
  refine ⟨phase, reverse, fun t => ?_⟩
  change closedPieceAmbientMap Δ F z
    ((finiteCutQuotientSurface Δ hf F hs hd z hz).project
      ((finiteCutAxis Δ hf F hs hd z hz c).axis t)) =
    OrbitSurface.projection Δ ((Classes.representative Δ
      (ambientPrimitiveImage Δ F z hz hs hd c)).axis
        (if reverse then phase - t else phase + t))
  rw [finiteCutQuotientSurface_ambient_project Δ hf F hs hd z hz _
    ((finiteCutAxis Δ hf F hs hd z hz c).in_domain t)]
  exact he t

end WP.Geometry.HyperbolicModel.FiniteCut.IntrinsicBoundary
