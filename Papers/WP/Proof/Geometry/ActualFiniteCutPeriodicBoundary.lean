import Papers.WP.Proof.Geometry.ActualFiniteCutSideStabilizer

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge Axial ConvexDomain Axial.Periods
open WP.External.HyperbolicPacking

section OriginalGenerator
variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ]

/-- Conjugating the original primitive deck generator does not introduce a root. -/
lemma cutLiftGenerator_primitive (c : Classes.Primitive Δ) (γ : Δ)
    (δ : Δ) (m : ℕ) (hm : 2 ≤ m) : δ ^ m ≠ cutLiftGenerator Δ c γ := by
  intro he
  let u := Classes.representative Δ c
  let a : Δ := (deckEquiv Δ).symm u.deck
  have hroot : (γ⁻¹ * δ * γ)^m = a := by
    calc
      (γ⁻¹ * δ * γ)^m = γ⁻¹ * δ^m * γ := by
        simpa only [MulAut.conj_apply, inv_inv] using (map_pow (MulAut.conj γ⁻¹) δ m).symm
      _ = a := by rw [he]; dsimp only [cutLiftGenerator, a, u]; group
  apply u.primitive (deckEquiv Δ (γ⁻¹ * δ * γ)) m hm
  rw [← map_pow, hroot]
  exact (deckEquiv Δ).apply_symm_apply u.deck

end OriginalGenerator

section RawAxis

variable (Γ : Subgroup SL(2, ℝ))
variable (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hgeo : LocallyGeodesicBoundary C) (a : ℝ → ℍ) (ha : Isometry a)
variable (P : SL(2, ℝ)) (hP : range (conjugateAxis P) ⊆ frontier C)
variable (hrange : range a = range (conjugateAxis P))

/-- The raw original axis parametrization, retaining its own origin and orientation. -/
def rawBoundaryParam (t : ℝ) : boundaryLineTrace Γ C hInv hc P :=
  ⟨boundaryProjection Γ C hInv hc
    ⟨a t, hP (hrange ▸ mem_range_self t)⟩,
    ⟨⟨a t, hP (hrange ▸ mem_range_self t)⟩,
      show a t ∈ range (conjugateAxis P) from hrange ▸ mem_range_self t, rfl⟩⟩

include ha hgeo in
lemma rawBoundaryParam_openQuotient :
    IsOpenQuotientMap (rawBoundaryParam (Γ := Γ) (C := C) (hInv := hInv) (hc := hc)
      (a := a) (P := P) (hP := hP) (hrange := hrange)) := by
  let b : ℝ → frontier C := fun t => ⟨a t, hP (hrange ▸ mem_range_self t)⟩
  have hb : Isometry b := fun s t => ha.edist_eq s t
  have hr : range b = boundaryLine C P := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      change a t ∈ range (conjugateAxis P)
      exact hrange ▸ mem_range_self t
    · intro hz
      change z.val ∈ range (conjugateAxis P) at hz
      obtain ⟨t, ht⟩ := hrange.symm ▸ hz
      exact ⟨t, Subtype.ext ht⟩
  have ho : IsOpenEmbedding b := ⟨hb.isEmbedding, hr ▸ (boundaryLine_isClopen C hgeo P hP).isOpen⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨z, w, hw, rfl⟩
    change w.val ∈ range (conjugateAxis P) at hw
    obtain ⟨t, ht⟩ := hrange.symm ▸ hw
    exact ⟨t, Subtype.ext (congrArg (boundaryProjection Γ C hInv hc) (Subtype.ext ht))⟩
  · exact ((boundaryProjection_openQuotient Γ C hInv hc).continuous.comp hb.continuous).subtype_mk _
  · exact ((boundaryProjection_openQuotient Γ C hInv hc).isOpenMap.comp ho.isOpenMap).codRestrict _

variable [IsCancelSMul Γ ℍ]

include C hInv hgeo ha P hP hrange in
/-- Exact quotient fibers of the raw axis use genuine deck shifts, without compactness. -/
lemma raw_boundary_axis_fiber (s t : ℝ) :
    OrbitSurface.projection Γ (a s) = OrbitSurface.projection Γ (a t) ↔
      t - s ∈ shifts Γ a := by
  constructor
  · intro he
    obtain ⟨η, hη⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp he
    have hs : a s ∈ range (conjugateAxis P) := hrange ▸ mem_range_self s
    obtain ⟨u, hu⟩ := hs
    have ht : a t ∈ range (conjugateAxis P) := hrange ▸ mem_range_self t
    have hline : range (conjugateAxis (η * P)) = range (conjugateAxis P) :=
      boundaryLine_eq_of_meet C hgeo _ _ (smul_boundaryLine Γ C hInv P hP η) hP
        ⟨a t, ⟨u, by
          calc
            conjugateAxis (η * P) u = (η : SL(2, ℝ)) • conjugateAxis P u := by
              simp only [conjugateAxis, mul_smul]
            _ = a t := by rw [hu]; exact hη⟩, ht⟩
    have hpres (r : ℝ) : (η : SL(2, ℝ)) • a r ∈ range a := by
      rw [hrange, ← hline]
      obtain ⟨v, hv⟩ := hrange ▸ mem_range_self (f := a) r
      refine ⟨v, ?_⟩
      calc
        conjugateAxis (η * P) v = (η : SL(2, ℝ)) • conjugateAxis P v := by
          simp only [conjugateAxis, mul_smul]
        _ = (η : SL(2, ℝ)) • a r := by rw [hv]
    obtain ⟨q, hq⟩ := shift_of_line_preserved Γ a ha η hpres
    have hst : s + q = t := ha.injective ((hq s).symm.trans hη)
    refine ⟨η, fun r => ?_⟩
    convert hq r using 2
    linarith only [hst]
  · rintro ⟨η, hη⟩
    have he := congrArg (OrbitSurface.projection Γ) (hη s)
    rw [show s + (t - s) = t by ring] at he
    exact (OrbitSurface.projection_smul Γ η (a s)).symm.trans he

variable [DiscreteTopology Γ]

include hgeo ha hP hrange in
/-- A positive known genuine shift group constructs a pointwise boundary circle directly;
compactness of the entire surface is not a hypothesis. -/
theorem exists_raw_boundary_circle_homeomorph (q : ℝ) (hq : 0 < q)
    (hshift : shifts Γ a = AddSubgroup.zmultiples q) :
    ∃ e : AddCircle q ≃ₜ boundaryLineTrace Γ C hInv hc P,
      ∀ t : ℝ, (e (t : AddCircle q)).val.val.val = OrbitSurface.projection Γ (a t) := by
  let f := rawBoundaryParam (Γ := Γ) (C := C) (hInv := hInv) (hc := hc)
      (a := a) (P := P) (hP := hP) (hrange := hrange)
  have hf := rawBoundaryParam_openQuotient (Γ := Γ) (C := C) (hInv := hInv) (hc := hc)
    (hgeo := hgeo) (a := a) (ha := ha) (P := P) (hP := hP) (hrange := hrange)
  have hper : Function.Periodic f q := by
    intro t
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    have hqmem : q ∈ shifts Γ a := by rw [hshift]; exact AddSubgroup.mem_zmultiples q
    exact projected_periodic_of_mem_shifts Γ a hqmem t
  let g : AddCircle q → boundaryLineTrace Γ C hInv hc P := hper.lift
  have hg : Continuous g := isQuotientMap_quotient_mk'.continuous_iff.mpr hf.continuous
  have hi : Function.Injective g := by
    intro x y he
    induction x using Quotient.inductionOn with | _ s =>
    induction y using Quotient.inductionOn with | _ t =>
    have hp := congrArg (fun z : boundaryLineTrace Γ C hInv hc P => z.val.val.val) he
    have hm := (raw_boundary_axis_fiber (Γ := Γ) (C := C) (hInv := hInv) (hgeo := hgeo)
      (a := a) (ha := ha) (P := P) (hP := hP) (hrange := hrange) s t).mp hp
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    simpa only [neg_sub] using (AddSubgroup.zmultiples q).neg_mem
      (show t - s ∈ AddSubgroup.zmultiples q from hshift ▸ hm)
  have hs : Function.Surjective g := by
    intro z
    obtain ⟨t, ht⟩ := hf.surjective z
    exact ⟨(t : AddCircle q), ht⟩
  have : Fact (0 < q) := ⟨hq⟩
  let e := (isHomeomorph_iff_continuous_bijective.mpr ⟨hg, hi, hs⟩).homeomorph g
  exact ⟨e, fun _ => rfl⟩

end RawAxis

section ActualCut

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F) (c : Classes.Primitive Δ) (hcF : c ∈ F) (γ : Δ)
variable (hL : axisLift Δ c γ ⊆ frontier (pieceDomain Δ F z))

include hs hd hz hcF hL in
lemma cutLiftGenerator_mem_pieceGroup :
    (cutLiftGenerator Δ c γ : SL(2, ℝ)) ∈ pieceGroup Δ F z :=
  Subgroup.mem_map.mpr ⟨cutLiftGenerator Δ c γ,
    cutLiftGenerator_mem_pieceStabilizer Δ F hs hd z hz c hcF γ hL, rfl⟩

/-- The actual primitive axis in the actual intrinsic subgroup keeps every original datum. -/
def cutLiftPrimitiveAxis : PrimitiveAxis (DeckGroup (pieceGroup Δ F z)) univ where
  deck := deckEquiv (pieceGroup Δ F z)
    ⟨cutLiftGenerator Δ c γ, cutLiftGenerator_mem_pieceGroup Δ F hs hd z hz c hcF γ hL⟩
  axis := cutLiftAxis Δ c γ
  isometry := cutLiftAxis_isometry Δ c γ
  period := Classes.length Δ c
  period_pos := (Classes.representative Δ c).period_pos
  translates t := by
    rw [deckEquiv_apply]
    exact cutLiftGenerator_translates Δ c γ t
  in_domain _ := mem_univ _
  primitive δ m hm he := by
    have hh := congrArg (deckEquiv (pieceGroup Δ F z)).symm he
    simp only [map_pow, MulEquiv.symm_apply_apply] at hh
    let δΔ : Δ := ⟨(deckEquiv (pieceGroup Δ F z)).symm δ,
      pieceGroup_le Δ F z ((deckEquiv (pieceGroup Δ F z)).symm δ).property⟩
    apply cutLiftGenerator_primitive Δ c γ δΔ m hm
    apply Subtype.ext
    exact congrArg (fun g : pieceGroup Δ F z => (g : SL(2, ℝ))) hh

include hs hd hz hcF hL in
/-- The intrinsic least positive period and all shifts equal the original primitive length. -/
theorem cutLift_actual_period :
    0 < Classes.length Δ c ∧
      IsLeast {q : ℝ | 0 < q ∧ Function.Periodic
        (OrbitSurface.projection (pieceGroup Δ F z) ∘ cutLiftAxis Δ c γ) q}
          (Classes.length Δ c) ∧
      shifts (pieceGroup Δ F z) (cutLiftAxis Δ c γ) =
        AddSubgroup.zmultiples (Classes.length Δ c) := by
  let u := cutLiftPrimitiveAxis Δ F hs hd z hz c hcF γ hL
  refine ⟨u.period_pos, primitiveAxis_period_isLeast _ u, ?_⟩
  ext q
  rw [← periodic_iff_mem_shifts _ _ (cutLiftAxis_isometry Δ c γ).continuous]
  change Function.Periodic (OrbitSurface.projection (pieceGroup Δ F z) ∘ u.axis) q ↔ _
  rw [primitiveAxis_periodic_iff _ u, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, eq_comm]
  rfl

include hs hd hz hcF hL in
/-- A true physical boundary circle in the same Q, with the exact original primitive length
and the exact translated original point parametrization; no compact-surface/B premise. -/
theorem cutLift_boundary_circle_homeomorph :
    ∃ e : AddCircle (Classes.length Δ c) ≃ₜ
        boundaryLineTrace (pieceGroup Δ F z) (pieceDomain Δ F z)
          (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) (liftFrame Δ c γ),
      ∀ t : ℝ, (e (t : AddCircle (Classes.length Δ c))).val.val.val =
        OrbitSurface.projection (pieceGroup Δ F z) (cutLiftAxis Δ c γ t) := by
  have hP : range (conjugateAxis (liftFrame Δ c γ)) ⊆ frontier (pieceDomain Δ F z) := by
    rwa [← axisLift_eq_normalized]
  exact exists_raw_boundary_circle_homeomorph (Γ := pieceGroup Δ F z)
    (C := pieceDomain Δ F z) (hInv := pieceDomain_invariant Δ F z)
    (hc := pieceDomain_closed Δ F z)
    (hgeo := pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (a := cutLiftAxis Δ c γ) (ha := cutLiftAxis_isometry Δ c γ)
    (P := liftFrame Δ c γ) (hP := hP)
    (hrange := (cutLiftAxis_range Δ c γ).trans (axisLift_eq_normalized Δ c γ))
    (Classes.length Δ c) (Classes.representative Δ c).period_pos
    (cutLift_actual_period Δ F hs hd z hz c hcF γ hL).2.2

end ActualCut

end WP.Geometry.HyperbolicModel.FiniteCut
