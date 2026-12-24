import Papers.WP.Proof.Critical.SupercriticalEndpointWaists.CapScoreCheeger
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalRatio
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningInternalSidesTopology

/-! Comparing the original ambient and internal geodesic infima on the
same complete surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.EndpointCuts

open Set MeasureTheory WP.External
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.CommonBoundary WP.V5.EndpointWaists
open scoped ENNReal BigOperators

universe u v w

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {g n : ℕ} {X : G.Moduli g n (fun _ => 0)}

private def complementComponentEquiv {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (e : Y ≃ₜ Z) : ConnectedComponents Y ≃ ConnectedComponents Z where
  toFun := e.continuous.connectedComponentsMap
  invFun := e.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e p)) = ConnectedComponents.mk p
    rw [e.symm_apply_apply]
  right_inv c := by
    obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm p)) = ConnectedComponents.mk p
    rw [e.apply_symm_apply]

/-- A complete intrinsic model mapped by its original point map onto the
whole ambient surface gives the same physical cut test on each internal
candidate, with unchanged frontier, side areas and total length. -/
theorem commonBoundaryCheegerInf_le_fullIntrinsic
    (R : IntrinsicPiece (A.model g n X))
    (e : R.model.surface.Point ≃ₜ (A.model g n X).surface.Point)
    (he : ⇑e = R.point)
    (hArea : ∀ U : Set R.model.surface.Point,
      (A.model g n X).surface.area (e '' U) = R.model.surface.area U) :
    commonBoundaryCheegerInf A X ≤ internalCommonBoundaryInfimum R := by
  apply le_sInf
  rintro _ ⟨m, hm, β, hsimple, hdis, hint, htwo, hfront, rfl⟩
  let f := internalPruningProjection A R β
  have hTrace (i : Fin m) :
      (A.model g n X).curves.trace (A.primitiveEquiv g n X (f i)) =
        e '' R.model.curves.trace (β i) := by
    rw [he]
    exact internalPruningProjection_trace A R β i
  have hmem (p : R.model.surface.Point) :
      p ∈ internalPruningComplement R β ↔ e p ∈ cutComplement A f := by
    constructor
    · intro hp i hi
      rw [hTrace] at hi
      obtain ⟨q, hq, hEq⟩ := hi
      exact hp i (e.injective hEq ▸ hq)
    · intro hp i hi
      exact hp i (hTrace i ▸ mem_image_of_mem e hi)
  let ec := e.subtype hmem
  let equiv := complementComponentEquiv ec
  have hSide (c : ConnectedComponents (internalPruningComplement R β)) :
      physicalComponentRegion A f (equiv c) = e '' internalPruningSide R β c := by
    ext p
    constructor
    · rintro ⟨hp, hclass⟩
      let q : cutComplement A f := ⟨p, hp⟩
      refine ⟨(ec.symm q).val, ⟨ec.symm q, ?_, rfl⟩, ?_⟩
      · apply equiv.injective
        change ConnectedComponents.mk (ec (ec.symm q)) = equiv c
        rw [ec.apply_symm_apply]
        exact hclass
      · change (ec (ec.symm q)).val = q.val
        rw [ec.apply_symm_apply]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨(ec p).property, ?_⟩
      change equiv (ConnectedComponents.mk p) = equiv c
      exact congrArg equiv hp
  have hPhysical : PhysicalCommonBoundary A f := by
    refine ⟨(Nat.card_congr equiv).symm.trans htwo, ?_⟩
    intro i c
    obtain ⟨d, rfl⟩ := equiv.surjective c
    rw [hTrace, hSide, ← e.image_frontier]
    exact image_mono (hfront i d)
  obtain ⟨hinj, hs, hd, _, hL⟩ := internalPruningProjection_geometry A R β hsimple hdis hint
  let L := ∑ i, R.model.curves.length (β i)
  let size := fun c => R.model.surface.area (internalPruningSide R β c)
  let s : ℝ≥0∞ := ⨅ c, size c
  have hLpos : 0 < L := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact Finset.sum_pos (fun i _ => (R.model.curves.representative (β i)).period_pos)
      Finset.univ_nonempty
  by_cases hzero : s = 0
  · change commonBoundaryCheegerInf A X ≤ ENNReal.ofReal L / s
    rw [hzero, ENNReal.div_zero (ne_of_gt (ENNReal.ofReal_pos.mpr hLpos))]
    exact le_top
  have hFinite (c) : size c ≠ ∞ := by
    exact ne_of_lt ((measure_mono (subset_univ _)).trans_lt
      (R.model.gauss_bonnet ▸ ENNReal.ofReal_lt_top))
  have hTop : s ≠ ∞ := by
    have hNonempty : Nonempty (ConnectedComponents (internalPruningComplement R β)) :=
      (Nat.card_ne_zero.mp (by rw [htwo]; decide)).1
    obtain ⟨c⟩ := hNonempty
    exact ne_of_lt ((iInf_le size c).trans_lt (lt_top_iff_ne_top.mpr (hFinite c)))
  have hpos : 0 < s.toReal := ENNReal.toReal_pos hzero hTop
  let ratio : ℝ := L / s.toReal
  have hr : 0 ≤ ratio := div_nonneg hLpos.le hpos.le
  have hevent : X ∈ physicalCommonBoundaryRatioEvent A g n ratio := by
    refine ⟨m, hm, f, hinj, hs, hd, hPhysical, ?_⟩
    intro c
    obtain ⟨d, rfl⟩ := equiv.surjective c
    rw [hSide, hArea, hL]
    change L ≤ ratio * (size d).toReal
    have hsd := ENNReal.toReal_mono (hFinite d) (iInf_le size d)
    calc
      L = ratio * s.toReal := (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hsd hr
  change commonBoundaryCheegerInf A X ≤ ENNReal.ofReal L / s
  rw [← ENNReal.ofReal_toReal hTop, ← ENNReal.ofReal_div_of_pos hpos]
  exact iInf_le _ (⟨ratio, hr, hevent⟩ :
    {q : ℝ // 0 ≤ q ∧ X ∈ physicalCommonBoundaryRatioEvent A g n q})

end WP.V5.EndpointCuts
