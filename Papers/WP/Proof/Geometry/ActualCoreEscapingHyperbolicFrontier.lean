import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.ConvexCoreTruncation
import Papers.WP.Proof.Geometry.ActualCoreFunnelComponents
import Papers.WP.Proof.Geometry.ActualCuspAnnuli
import Papers.WP.Proof.Geometry.PowerAxisRange
import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.CuspMeridianMonodromy

/-! A literal hyperbolic circuit escaping the actual quotient must be carried
by a physical funnel, and its original axis is an actual core frontier. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology unitInterval
open Set

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial Axial.Classification Axial.AxisClassification PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.BorderedWP.TraceCoordinates WP.Geometry.HyperbolicModel.FreeLoops

private theorem actual_deck_in_deep_cusp_is_power (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (d : Γ) (x : ℍ) (p : Path x (d • x))
    (c : ParabolicCuspClass Γ)
    (hp : ∀ t, OrbitSurface.projection Γ (p t) ∈ cuspClassRegionAt Γ fillCut c) :
    ∃ (b : Γ) (n : ℤ), d = b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  let l := Loops.projectedLoop Γ d p
  let e : OrbitSurface.projection Γ ⁻¹' {OrbitSurface.projection Γ x} := ⟨x, rfl⟩
  obtain ⟨b, n, hMono⟩ := original_full_cusp_chart_loop_monodromy Γ c e (Path.refl _) l hp
  have hClass : FundamentalGroup.fromPath
      ⟦(Path.refl _).trans (l.trans (Path.refl _).symm)⟧ = Loops.projectedLoopClass Γ d p := by
    change Path.Homotopic.Quotient.mk _ = Path.Homotopic.Quotient.mk l
    simp only [Path.refl_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
  rw [hClass] at hMono
  change ((Loops.fundamentalGroupEquiv Γ x) (Loops.projectedLoopClass Γ d p)).unop = _ at hMono
  rw [Loops.fundamentalGroupEquiv_projectedLoop] at hMono
  exact ⟨b, n, hMono⟩

private theorem actual_hyperbolic_not_cusp_power (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (d : Γ)
    (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (c : ParabolicCuspClass Γ) (b : Γ) (n : ℤ) :
    d ≠ b * (cuspClassPrimitive Γ c).val ^ n * b⁻¹ := by
  intro h
  let γ := (cuspClassPrimitive Γ c).val
  obtain ⟨P, q, hq, hForm⟩ := exists_nonzero_parabolic_frame Γ γ (cuspClassPrimitive Γ c).property
  have ht := signed_inFrame_zpow_in_cusp_frame P (γ : SL(2, ℝ)) q hq hForm n
  have he : Matrix.trace (inFrame P ((γ : SL(2, ℝ)) ^ n)).val =
      Matrix.trace (((γ : SL(2, ℝ)) ^ n)).val := by
    simpa only [inFrame, inv_inv] using trace_conjugate ((γ : SL(2, ℝ)) ^ n) P⁻¹
  rw [h, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow,
    trace_conjugate, ← he] at hd
  rcases ht with h₁ | h₁ <;> rw [h₁] at hd <;> norm_num [unipotent, Matrix.trace_fin_two] at hd

/-- Escaping hyperbolic monodromy has its whole literal axis in the
physical frontier of this actual finite-area convex domain. -/
theorem actual_escaping_hyperbolic_axis_subset_frontier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (hB : IsCompact (boundary Γ C)) (hArea : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)
    (d : Γ) (hd : 2 < |Matrix.trace (d : SL(2, ℝ)).val|)
    (hEsc : ∀ K : Set (OrbitSurface Γ), IsCompact K →
      ∃ x : ℍ, ∃ p : Path x (d • x), ∀ t, OrbitSurface.projection Γ (p t) ∉ K) :
    range (hyperbolicAxis (d : SL(2, ℝ)) hd) ⊆ frontier C := by
  obtain ⟨ε, hε, hεSmall, hTrim, hFinite, hInside⟩ :=
    finite_area_convex_core_parabolic_truncation Γ C hInv hc hconv hgeo o ho hB hArea
  let : Finite (ParabolicCuspClass Γ) := hFinite
  let π := OrbitSurface.projection Γ
  let U := cuspClassRegionAt Γ ε
  let V := cuspClassRegionAt Γ fillCut
  let R := ⋃ c, closure (U c \ V c)
  have hR : IsCompact R := by
    apply isCompact_iUnion
    intro c
    let γ := cuspClassPrimitive Γ c
    obtain ⟨P, q, hq, hForm⟩ := exists_nonzero_parabolic_frame Γ γ.val γ.property
    change IsCompact (closure (U c \ V c))
    rw [show U c = cuspRegion Γ ε γ.val from cuspClassRegionAt_representative Γ ε c,
      show V c = cuspRegion Γ fillCut γ.val from cuspClassRegionAt_representative Γ fillCut c]
    exact isCompact_closure_cuspRegion_sdiff Γ γ.val P q hForm hq fillCut ε fillCut_pos hε
  obtain ⟨x, p, hp⟩ := hEsc ((imageDomain Γ C \ parabolicThinPart Γ ε) ∪ R) (hTrim.union hR)
  let l := Loops.projectedLoop Γ d p
  have hl (t : unitInterval) : l t = π (p t) := rfl
  have hUnion : range l ⊆ (imageDomain Γ C)ᶜ ∪ (⋃ c, U c) := by
    rintro _ ⟨t, rfl⟩
    have hAvoid : l t ∉ (imageDomain Γ C \ parabolicThinPart Γ ε) ∪ R := hp t
    by_cases h : l t ∈ imageDomain Γ C
    · right
      rw [← parabolicThinPart_eq_cuspClassRegions]
      by_contra hn
      exact hAvoid (Or.inl ⟨h, hn⟩)
    · exact Or.inl h
  have hDis : Disjoint (imageDomain Γ C)ᶜ (⋃ c, U c) := by
    rw [← parabolicThinPart_eq_cuspClassRegions, Set.disjoint_left]
    exact fun _ ha hb => ha (interior_subset (hInside hb))
  rcases (isPreconnected_range l.continuous).subset_or_subset
      (imageDomain_closed Γ C hInv hc).isOpen_compl
      (isOpen_iUnion (isOpen_cuspClassRegionAt Γ ε)) hDis hUnion with hOut | hCusps
  · have hUp : range p ⊆ Cᶜ := by
      rintro _ ⟨t, rfl⟩ h
      exact (hOut (mem_range_self t)) ⟨p t, h, (hl t).symm⟩
    have hx : x ∈ range p := ⟨0, p.source⟩
    have hy : d • x ∈ range p := ⟨1, p.target⟩
    obtain ⟨i, hi⟩ := outside_covered_by_walls C hc hgeo o ho x (hUp hx)
    have hP := (isPreconnected_range p.continuous).subset_connectedComponentIn hx hUp
    have hDy : d • x ∈ wallOutside C o ho i := by
      rw [wallOutside_eq_connectedComponentIn C o ho hc hconv hgeo i hi]
      exact hP hy
    have hWall := deck_image_same_outside_preserves_wall C o ho Γ hInv hc hconv hgeo i d hi hDy
    let P := wallFrame C o ho i
    have hLine : range (conjugateAxis P) ⊆ frontier C :=
      (wallFrame_spec C o ho i).1 ▸ i.property.choose_spec.2
    obtain ⟨u, hu⟩ := exists_boundary_primitiveAxis_of_boundaryCompact Γ C hInv hc hgeo hB P hLine
    have hU : range u.axis = i.val := (congrArg range hu).trans (wallFrame_spec C o ho i).1
    have hDu (t : ℝ) : (d : SL(2, ℝ)) • u.axis t ∈ range u.axis := by
      rw [hU, ← hWall]
      exact mem_image_of_mem _ (hU ▸ mem_range_self _)
    obtain ⟨n, hn⟩ := primitive_axis_stabilizer_eq_zpower Γ u d hDu
    let a := (deckEquiv Γ).symm u.deck
    have ha : u.deck = deckEquiv Γ a := ((deckEquiv Γ).apply_symm_apply u.deck).symm
    have hA := representedAxis_hyperbolic Γ u a ha
    have he : (d : SL(2, ℝ)) = (a : SL(2, ℝ)) ^ n := congrArg Subtype.val hn
    rw [WP.Geometry.HyperbolicCollar.range_hyperbolicAxis_eq_of_zpow _ _ hd hA n he,
      ← representedAxis_range_eq Γ u a hA ha, hU]
    exact i.property.choose_spec.2
  · have hV : range l ⊆ ⋃ c, V c := by
      rintro _ ⟨t, rfl⟩
      obtain ⟨c, hC⟩ := mem_iUnion.mp (hCusps (mem_range_self t))
      refine mem_iUnion.mpr ⟨c, ?_⟩
      by_contra hn
      exact hp t (Or.inr (mem_iUnion.mpr ⟨c, subset_closure ⟨hC, hn⟩⟩))
    obtain ⟨c, hC⟩ := mem_iUnion.mp (hV (mem_range_self (0 : unitInterval)))
    let W := ⋃ j : {j : ParabolicCuspClass Γ // j ≠ c}, V j.val
    have hSep : Disjoint (V c) W := by
      rw [disjoint_iUnion_right]
      intro j
      exact (cuspClassClosedTails_pairwiseDisjoint Γ fillCut fillCut_pos
         (by norm_num [fillCut]) (Ne.symm j.property)).mono subset_closure subset_closure
    have hCover : range l ⊆ V c ∪ W := by
      intro z hz
      obtain ⟨j, hj⟩ := mem_iUnion.mp (hV hz)
      by_cases h : j = c
      · exact Or.inl (h ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
    have hAll := (isPreconnected_range l.continuous).subset_left_of_subset_union
      (isOpen_cuspClassRegionAt Γ fillCut c)
      (isOpen_iUnion fun j : {j : ParabolicCuspClass Γ // j ≠ c} =>
        isOpen_cuspClassRegionAt Γ fillCut j.val)
      hSep hCover ⟨l 0, mem_range_self _, hC⟩
    obtain ⟨b, n, hn⟩ := actual_deck_in_deep_cusp_is_power Γ d x p c
      (fun t => hAll (mem_range_self t))
    exact (actual_hyperbolic_not_cusp_power Γ d hd c b n hn).elim

end WP.Geometry.HyperbolicModel.ConvexDomain
