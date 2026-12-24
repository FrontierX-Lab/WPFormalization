import Papers.WP.Proof.Geometry.ActualFiniteCutNeckPush

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.CuspPush

open PrimitiveAxisBridge ConvexDomain WP.Geometry.HyperbolicCusps
open PhysicalCuspLabels WP.Topology WP.Topology.FiniteCircleComponents
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "Q" => finiteCutQuotientSurface Δ hf F hs hd z hz

/-- The standard model deletes only the genuinely cusp-labelled boundary components. -/
theorem pair_cusp_deletion (Bfree : Set Ke) {g m : ℕ}
    (U : StandardOrientable.PairModel Ke Bfree g m)
    (hBF : Bfree = markedCoreBoundary Δ F hs hd z hz hf) :
    ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
      (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
      ∃ SB : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
          StandardOrientable.boundary g m,
        (∀ v, (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v)) ∧
        ∃ L : ConnectedComponents (StandardOrientable.boundary g m) ≃
            ConnectedComponents (boundary Γ C) ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i) ∧
          (let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
           Z = ⋃ c : ParabolicCuspClass Γ,
             range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val)) ∧
          (∀ x : StandardOrientable.boundary g m,
            x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
              ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c) ∧
          ∃ E : (Q).Point ≃ₜ ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ),
            (∀ p, (E p).val = U.homeomorph (P p).val) ∧
            ∀ p, p ∈ boundary Γ C ↔ (E p).val ∈ StandardOrientable.boundary g m := by
  obtain ⟨_H, _hA, _hAi, P, _hPv, hPfix, _hPh⟩ :=
    exists_original_neck_push Δ F z hz hf hs hd
  let HB := (markedCircleHomeomorph Δ F hs hd z hz hf).trans
    (Homeomorph.setCongr hBF.symm)
  let SB := HB.trans U.boundaryHomeomorph
  have hSB (v) : (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v) := rfl
  let L := (homeomorphComponents SB.symm).trans
    (sigmaComponents (markedIndex Δ F z) fun i => AddCircle (markedPeriod Δ F hs hd z hz i))
  have hL (i) (u) : L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i := by
    change sigmaComponents _ _ (ConnectedComponents.mk (SB.symm (SB ⟨i, u⟩))) = i
    rw [SB.symm_apply_apply]
    exact sigmaComponents_mk _ (fun k => AddCircle (markedPeriod Δ F hs hd z hz k)) i u
  have hZ : U.homeomorph '' neckSet Δ F z hz hf hs hd =
      ⋃ c : ParabolicCuspClass Γ,
        range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val) := by
    ext x
    constructor
    · rintro ⟨p, hp, hpx⟩
      obtain ⟨c, u, rfl⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨c, u, ?_⟩
      exact (hSB ⟨.inr c, u⟩).trans hpx
    · intro hx
      obtain ⟨c, u, hu⟩ := mem_iUnion.mp hx
      exact ⟨coreNeck Δ F hs hd z hz hf c u, mem_iUnion.mpr ⟨c, u, rfl⟩,
        (hSB ⟨.inr c, u⟩).symm.trans hu⟩
  have hZcomponents (x : StandardOrientable.boundary g m) :
      x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
        ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c := by
    rw [hZ]
    constructor
    · intro hx
      obtain ⟨c, u, hu⟩ := mem_iUnion.mp hx
      have he : SB ⟨.inr c, u⟩ = x := Subtype.ext hu
      exact ⟨c, he ▸ hL (.inr c) u⟩
    · rintro ⟨c, hc⟩
      obtain ⟨⟨i, u⟩, hi⟩ := SB.surjective x
      have hl : i = .inr c := (hL i u).symm.trans
        ((congrArg (fun y => L (ConnectedComponents.mk y)) hi).trans hc)
      cases i with
      | inl k => cases hl
      | inr d =>
        have he : d = c := Sum.inr.inj hl
        subst d
        exact mem_iUnion.mpr ⟨c, u, congrArg Subtype.val hi⟩
  let Ucut : ↥((neckSet Δ F z hz hf hs hd)ᶜ) ≃ₜ
      ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ) :=
    U.homeomorph.subtype (fun _ => (not_congr U.homeomorph.injective.mem_set_image).symm)
  let E := P.trans Ucut
  have hE (p) : (E p).val = U.homeomorph (P p).val := rfl
  have hphys (p : (Q).Point) : (P p).val ∈ range (corePhysicalPoint Δ F hs hd z hz hf) ↔
      p ∈ boundary Γ C := by
    constructor
    · rintro ⟨b, hb⟩
      have hh : P b.val = P p := by
        apply Subtype.ext
        apply Subtype.ext
        exact (hPfix b.val b.property).trans (congrArg (fun v : Ke => v.val) hb)
      exact P.injective hh ▸ b.property
    · intro hp
      refine ⟨⟨p, hp⟩, ?_⟩
      exact Subtype.ext (hPfix p hp).symm
  have hmarked (p : (Q).Point) : (P p).val ∈ Bfree ↔ p ∈ boundary Γ C := by
    rw [hBF]
    change ((P p).val ∈ range (corePhysicalPoint Δ F hs hd z hz hf) ∨
      (P p).val ∈ neckSet Δ F z hz hf hs hd) ↔ _
    constructor
    · rintro (hp | hn)
      · exact (hphys p).mp hp
      · exact False.elim ((P p).property hn)
    · intro hp
      exact Or.inl ((hphys p).mpr hp)
  refine ⟨P, hPfix, SB, hSB, L, hL, hZ, hZcomponents, E, hE, ?_⟩
  intro p
  rw [hE]
  exact (hmarked p).symm.trans (U.mem_boundary_iff (P p).val)

open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicMargulis Axial.AxisClassification
local notation "o" => finiteCutInteriorCoreCenter Δ F z hz hf
local notation "T" => relativePhysicalSupportLines Δ F z hz hf hs hd
local notation "D" => relativeFiniteCutDomain Δ F z hz hf

/-- ONE original polygon tuple supplies both the standard core and genuine cusp deletion. -/
theorem exists_actual_standard_cusp_deletion (σ : ℝ) (hσ : 0 < σ) :
    ∃ G : Finset Γ, ∃ ℓ : (G ⊕ T) → ℂ →ᴬ[ℝ] ℝ,
    ∃ hc : klein o ∈ interior (affineRegion ℓ),
    ∃ hsub : affineRegion ℓ ⊆ closedBall (0 : ℂ) 1,
    ∃ label : Fin (affineVertices ℓ).card → G ⊕ T,
    ∃ P : MixedIdealIndex ℓ (klein o) hc → SL(2, ℝ),
    ∃ q : MixedIdealIndex ℓ (klein o) hc → ℝ,
    ∃ δ : ℝ, ∃ hq : ∀ i, q i ≠ 0, ∃ hδ : 0 < δ,
    ∃ hδe : δ ≤ finiteCutCoreDepth Δ F z hz,
      (δ < σ ∧ δ < finiteCutCoreDepth Δ F z hz ∧ δ < 1 / 8) ∧
    ∃ hm : ∀ a : MixedBoundaryPiece ℓ (klein o) hc, ∀ t : unitInterval,
      mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub a t ∈
        relativeFiniteCutTruncatedDomain Δ F z hz hf δ,
      let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
      let arc := mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub
      let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe
      let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc hm q0
      let Bfree := freeArcImage (fun i => ∃ t : T, label i = .inr t) Q0
      ∃ g m : ℕ, ∃ U : StandardOrientable.PairModel Ke Bfree g m,
        Bfree = markedCoreBoundary Δ F hs hd z hz hf ∧
        StandardOrientable.HasPolygonGenus Ke Bfree g ∧
        m = Nat.card (ConnectedComponents (boundary Γ C)) + Nat.card (ParabolicCuspClass Γ) ∧
        (∀ g' m', StandardOrientable.PairModel Ke Bfree g' m' → g' = g ∧ m' = m) ∧
    ∃ P : (Q).Point ≃ₜ ↥((neckSet Δ F z hz hf hs hd)ᶜ),
      (∀ p ∈ boundary Γ C, (P p).val.val = p) ∧
      ∃ SB : (Σ i : markedIndex Δ F z, AddCircle (markedPeriod Δ F hs hd z hz i)) ≃ₜ
          StandardOrientable.boundary g m,
        (∀ v, (SB v).val = U.homeomorph (markedCircleMap Δ F hs hd z hz hf v)) ∧
        ∃ L : ConnectedComponents (StandardOrientable.boundary g m) ≃
            ConnectedComponents (boundary Γ C) ⊕ ParabolicCuspClass Γ,
          (∀ i u, L (ConnectedComponents.mk (SB ⟨i, u⟩)) = i) ∧
          (let Z := U.homeomorph '' neckSet Δ F z hz hf hs hd
           Z = ⋃ c : ParabolicCuspClass Γ,
             range (fun u : AddCircle (cuspClassShift Γ c) => (SB ⟨.inr c, u⟩).val)) ∧
          (∀ x : StandardOrientable.boundary g m,
            x.val ∈ U.homeomorph '' neckSet Δ F z hz hf hs hd ↔
              ∃ c : ParabolicCuspClass Γ, L (ConnectedComponents.mk x) = .inr c) ∧
          ∃ E : (Q).Point ≃ₜ ↥((U.homeomorph '' neckSet Δ F z hz hf hs hd)ᶜ),
            (∀ p, (E p).val = U.homeomorph (P p).val) ∧
            ∀ p, p ∈ boundary Γ C ↔ (E p).val ∈ StandardOrientable.boundary g m := by
  classical
  obtain ⟨G, hG, ℓ, hc, hclosure, hseam, hphysical, _hn, _hcycle,
    label, _hlabelInj, hlabel, hpoint, hsub, hcompact, _H, _hH, _htriangle, hfinite, _hpair,
    γ, P, q, _Y, hframe, _hY, δ, _hδp, hδσ, hδe, hδsmall, _hhigh, _hstrip, _havoid,
    _hdisj, hcut, _hcore, hside, _hboundary, _hKfront, _hPfront, _hJordan, _hfill,
    _p, _hpF, _hpI, _hpchar, _hFiniteLabels, _hMateRaw, _hA, _hpF0, _a0, _hτ, _b,
    _p', _hp'def, _hp'Sp, _hp'F, _hp'I, _hp'Seg, _hp'glue,
    _hm, _hInvMate, _hNoFixed, _hNorm, _hPhys, _hHoro, hq, hδ, hArcA, _hZero, _hCW,
    hMatching, harcs⟩ := exists_actual_relative_matching_pair Δ F z hz hf hs hd σ hσ
  let phys := fun i => ∃ t : T, label i = .inr t
  let side := fun i => {x : ℍ | klein x ∈ segment ℝ (orderedAffineVertex ℓ (klein o) hc i)
    (orderedAffineVertex ℓ (klein o) hc (finRotate (affineVertices ℓ).card i))}
  let level := fun i => D ∩ {x : ℍ | ((P i)⁻¹ • x).im = actualHorocycleHeight (q i) δ}
  let arc := mixedBoundaryArc ℓ (klein o) hc P q δ hq hδ hsub
  let A := relativeFiniteCutTruncatedDomain Δ F z hz hf δ
  let q0 := relativeTruncatedToOriginalCore Δ F z hz hf hs hd δ hδ hδe.le
  let Q0 := WP.Topology.FiniteActualArcs.projectArc A arc hArcA q0
  let Bfree := freeArcImage phys Q0
  have hsideF (i) (hi : phys i) : side i ⊆ frontier C ∩ D := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := (hfinite i hi).1 hx
    exact (klein_injective hyx) ▸ hy
  have hclass := actual_topology_family_open_physical_classification Δ F z hz hf hs hd
    G hG ℓ hc hclosure hpoint hcompact hseam hphysical label hlabel
  have hmarked := realMarkedSideImage_eq_boundary Γ C o ℓ hc phys
    (pieceDomain_invariant Δ F z) (pieceDomain_closed Δ F z) hclosure hpoint hsub hcompact
    (pieceDomain_geodesicallyConvex Δ F z)
    (component_subset_interior_domain Δ F z
      (finiteCutInteriorCoreCenter_mem_component Δ F z hz hf))
    (pieceDomain_locallyGeodesicBoundary Δ F hs hd z hz)
    (fun i x hx => (hclass i x hx).2)
  have hcover (p : Space Γ C) : p ∈ boundary Γ C ↔
      ∃ i, phys i ∧ ∃ x ∈ side i, OrbitSurface.projection Γ x = p.val := by
    rw [← hmarked]
    constructor
    · rintro ⟨i, hi, x, hx, hp⟩
      exact ⟨i, hi, x.val, hx, congrArg Subtype.val hp.symm⟩
    · rintro ⟨i, hi, x, hx, hp⟩
      exact ⟨i, hi, ⟨x, (hsideF i hi hx).2⟩, hx, Subtype.ext hp.symm⟩
  have hsideRange (i) : range (arc (.inl i)) =
      side i ∩ relativeFiniteCutTruncatedDomain Δ F z hz hf δ :=
    ((hside hq hδ).1 i).2.2.2.2.1
  have hlevelRange (i) : range (arc (.inr i)) = level i := (harcs i (hq i) hδ).2.1
  have hlevels := projected_ideal_levels_eq_canonical_frontiers Δ F z hz hf hs hd γ P q
    (fun i => (hframe i).2.1) hq (fun i => (hframe i).2.2.2.1) δ hδ hδe.le
    (hδsmall.trans (by norm_num)) hcut
  have hBF := freeArcImage_eq_markedCoreBoundary Δ F hs hd z hz hf phys side level δ hδ
    hδe.le (hδsmall.trans (by norm_num)) arc hArcA hsideRange hsideF hcover hlevelRange hlevels
  obtain ⟨_M, _hFixed, _η, _hη0, _hη1, _hηfree, _p'', _hAut, _hpF'', _hpI'', _hp,
    _hker, _E, _hval, _hFree, g, m, U, _hgen, _hcard, _heuler, _hunique⟩ := hMatching hδe.le
  change StandardOrientable.PairModel Ke Bfree g m at U
  have UM : StandardOrientable.PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf) g m :=
    hBF ▸ U
  have hcount := UM.boundary_components_card.symm.trans
    (markedBoundaryComponents_card Δ F hs hd z hz hf)
  refine ⟨G, ℓ, hc, hsub, label, P, q, δ, hq, hδ, hδe.le,
    ⟨hδσ, hδe, hδsmall⟩, hArcA, g, m, U, hBF, ⟨m, ⟨U⟩⟩, hcount, ?_, ?_⟩
  · intro g' m' U'
    exact StandardOrientable.parameters_unique U' U
  · exact pair_cusp_deletion Δ F z hz hf hs hd Bfree U hBF

end WP.Geometry.HyperbolicModel.FiniteCut.CuspPush
