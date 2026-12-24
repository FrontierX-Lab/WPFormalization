import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualEitherFermiSide
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedParallelLevels
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiParallelCompression

/-! An original curve can be placed on a new parallel in its actual
remaining radial gap while all previously placed parallels stay fixed. -/

noncomputable section
set_option autoImplicit false
open Function Metric Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Add one original primitive contour to nonempty already placed
parallels of its class. The new target is in the same actual cyclic gap,
and the motion fixes both those parallels and the given different classes.
All previously placed levels and the new target can be required to lie
in a given open set of allowed radii. -/
theorem exists_actual_next_fermi_parallel_in_allowed_gap {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (ρ : ℝ) (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (B : Finset ℝ) (hB : B.Nonempty)
    (Allowed : Set ℝ) (hAllowed : IsOpen Allowed) (hBAllowed : (B : Set ℝ) ⊆ Allowed) :
    let P := conjugator γ hγ
    let Rail (r : ℝ) := range (fun s : ℝ => π (P • fermiPoint r s))
    let Different (i : ι) := ∀ a : Γ, ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ r ∈ B, |r| < ρ ∧ Rail r ⊆ interior (imageDomain Γ C) ∧
      Disjoint (range (π ∘ q)) (Rail r)) →
    (∀ i, Different i → ∀ r ∈ B, Disjoint (fixed i).trace (Rail r)) →
    (∀ i, Different i ∨ ∃ r ∈ B, (δ i = γ ∨ δ i = γ⁻¹) ∧
      ∀ t : unitInterval, (originalFermiSecantChart P (Lδ i t)).im = r) →
    ∃ (R : ℝ) (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      R ∈ Allowed ∧ |R| < ρ ∧ R ∉ B ∧ (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  classical
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  let ell := translationLength (γ : SL(2, ℝ))
  let Rail (r : ℝ) := range (fun s : ℝ => π (P • fermiPoint r s))
  let Different (i : ι) := ∀ a : Γ, ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))
  let U := interior (imageDomain Γ C) \
    (range (π ∘ q) ∪ ⋃ i : {i // Different i}, (fixed i.val).trace)
  let V : Set ℝ := Allowed ∩ {r | |r| < ρ ∧ ∀ s, actualFermiCylinder Γ γ hγ (r,s) ∈ U}
  let u (t : ℝ) := (d (q t)).im
  dsimp only
  intro hFixedq hPrior hOther hCompanion
  have hCont : Continuous q := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hq.continuous
  have hPer : Periodic (π ∘ q) 1 := by
    intro t
    change π (q (t+1)) = π (q t)
    rw [hDeck,OrbitSurface.projection_smul]
  have hQCompact : IsCompact (range (π ∘ q)) := by
    rw [← hPer.image_Icc zero_lt_one 0,zero_add]
    exact isCompact_Icc.image ((OrbitSurface.continuous_projection Γ).comp hCont)
  have hU : IsOpen U := isOpen_interior.sdiff (hQCompact.isClosed.union
    (isClosed_iUnion_of_finite fun i : {i // Different i} =>
      (isCompact_range (fixed i.val).map.continuous).isClosed))
  have hV : IsOpen V := hAllowed.inter (isOpen_actualFermiRadialSet Γ γ hγ ρ U hU)
  have hBV : (B : Set ℝ) ⊆ V := by
    intro r hr
    refine ⟨hBAllowed hr,(hPrior r hr).1,fun t => ?_⟩
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
    rw [actualFermiCylinder_apply]
    have hRail : π (P • fermiPoint r s) ∈ Rail r := mem_range_self s
    refine ⟨(hPrior r hr).2.1 hRail,?_⟩
    rintro (hq' | hOther')
    · exact disjoint_left.mp (hPrior r hr).2.2 hq' hRail
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hOther'
      exact disjoint_left.mp (hOther i.val i.property r hr) hi hRail
  have hRep (x : ℍ) : P • fermiPoint (d x).im (d x).re = x := by
    apply d.injective
    rw [originalFermiSecantChart_point]
  have hu : Continuous u := Complex.continuous_im.comp (d.continuous.comp hCont)
  have huPer : Periodic u 1 := by
    intro t
    change (d (q (t+1))).im = (d (q t)).im
    rw [hDeck]
    conv_lhs => rw [← hRep (q t)]
    change (d ((γ : SL(2, ℝ)) • (conjugator γ hγ • fermiPoint (d (q t)).im (d (q t)).re))).im = _
    rw [fermiPoint_deck_angular_step (γ : SL(2, ℝ)) hγ (d (q t)).im (d (q t)).re,
      originalFermiSecantChart_point]
  have huCompact : IsCompact (range u) := by
    rw [← huPer.image_Icc zero_lt_one 0,zero_add]
    exact isCompact_Icc.image hu
  have huDis : Disjoint (range u) (B : Set ℝ) := by
    apply disjoint_left.mpr
    rintro y ⟨t,rfl⟩ hr
    have hQ : π (q t) ∈ Rail (u t) := ⟨(d (q t)).re,congrArg π (hRep (q t))⟩
    exact disjoint_left.mp (hPrior (u t) hr).2.2 (mem_range_self t) hQ
  obtain ⟨R,hRV,_,hGap⟩ := exists_new_level_in_same_finite_parallel_gap B hB V (range u) hV hBV
    huCompact (isPreconnected_range hu) (range_nonempty u) huDis
  have hNew (s : ℝ) : π (P • fermiPoint R s) ∈ U := by
    have he := hRV.2.2 (s : AddCircle ell)
    rw [actualFermiCylinder_apply] at he
    exact he
  have hRNot : R ∉ B := fun h => ((hGap R h).elim (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.1))
  let f := closedLoop_of_periodic_lift q hCont γ hDeck
  let L : C(unitInterval, ℍ) := ⟨fun t => q t.val,hCont.comp continuous_subtype_val⟩
  have hEnd : L 1 = (γ : SL(2, ℝ)) • L 0 := by
    change q 1 = γ • q 0
    simpa only [zero_add] using hDeck 0
  have hF : f.Simple := closedLoop_of_periodic_lift_simple q hCont γ hDeck hSimple
  have hEmbed := actualFermiCylinder_isOpenEmbedding Γ f hF L (fun _ => rfl) γ hEnd hγ ρ hρ
  have hRails (r : ℝ) (hr : r ∈ B) : Disjoint (Rail r) (Rail R) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,hEq⟩
    let A : {s : ℝ × AddCircle ell // |s.1| < ρ} := ⟨(r,(a : AddCircle ell)),(hPrior r hr).1⟩
    let D : {s : ℝ × AddCircle ell // |s.1| < ρ} := ⟨(R,(b : AddCircle ell)),hRV.2.1⟩
    have he : actualFermiCylinder Γ γ hγ D.val = actualFermiCylinder Γ γ hγ A.val := by
      change actualFermiCylinder Γ γ hγ (R,(b : AddCircle ell)) =
        actualFermiCylinder Γ γ hγ (r,(a : AddCircle ell))
      rwa [actualFermiCylinder_apply,actualFermiCylinder_apply]
    have hEqR : R = r := congrArg (fun v : {s : ℝ × AddCircle ell // |s.1| < ρ} => v.val.1)
      (hEmbed.injective he)
    exact hRNot (hEqR.symm ▸ hr)
  have hFixedNew (i : ι) : Disjoint (fixed i).trace (Rail R) := by
    rcases hCompanion i with hDiff | ⟨r,hr,_,hR⟩
    · apply disjoint_left.mpr
      rintro _ hi ⟨s,rfl⟩
      exact (hNew s).2 (Or.inr (mem_iUnion.mpr ⟨⟨i,hDiff⟩,hi⟩))
    · apply (hRails r hr).mono_left
      rintro _ ⟨t,rfl⟩
      refine ⟨(d (Lδ i t)).re,?_⟩
      change π (P • fermiPoint r (d (Lδ i t)).re) = (fixed i).map t
      have hR' : (d (Lδ i t)).im = r := hR t
      rw [← hR',hRep]
      exact congrFun (hLiftδ i) t
  have hNewIn : Rail R ⊆ interior (imageDomain Γ C) := by
    rintro _ ⟨s,rfl⟩
    exact (hNew s).1
  have hDis : Disjoint (range (π ∘ q)) (Rail R) := by
    apply disjoint_left.mpr
    rintro _ hq' ⟨s,rfl⟩
    exact (hNew s).2 (Or.inl hq')
  obtain ⟨M,w,hMove,hWDeck,hw,hwReg,hwSimple,hRange,hFix⟩ :=
    exists_actual_original_fermi_parallel_placement_with_separated_companions Δ F z hz γ hγ R
      (hRV.2.1.trans_le hρ) q hq hReg hSimple hDeck hInterior fixed hNonNull δ Lδ hLiftδ hEndδ
      hNewIn hDis hFixedq hFixedNew (by
        intro i
        rcases hCompanion i with hDiff | ⟨r,hr,hSame,hRadius⟩
        · exact Or.inl hDiff
        · refine Or.inr ⟨r,hSame,hRadius,?_⟩
          rcases hGap r hr with ⟨he,hGt⟩ | ⟨he,hLt⟩
          · exact Or.inl ⟨he,fun t => hGt (mem_range_self t)⟩
          · exact Or.inr ⟨he,fun t => hLt (mem_range_self t)⟩)
  exact ⟨R,M,w,hRV.1,hRV.2.1,hRNot,hMove,hWDeck,hw,hwReg,hwSimple,hRange,hFix⟩

include hz in
/-- Add one original primitive contour to nonempty already placed
parallels of its class. The new target is in the same actual cyclic gap,
and the motion fixes both those parallels and the given different classes. -/
theorem exists_actual_next_fermi_parallel_in_original_gap {ι : Type*} [Finite ι]
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hReg : ∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1)) (hDeck : ∀ t, q (t+1) = γ • q t)
    (hInterior : ∀ t, π (q t) ∈ interior (imageDomain Γ C))
    (fixed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (fixed i) ≠ 1)
    (δ : ι → Γ) (Lδ : ι → C(unitInterval, ℍ))
    (hLiftδ : ∀ i, π ∘ Lδ i = (fixed i).map)
    (hEndδ : ∀ i, Lδ i 1 = (δ i : SL(2, ℝ)) • Lδ i 0)
    (ρ : ℝ) (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (B : Finset ℝ) (hB : B.Nonempty) :
    let P := conjugator γ hγ
    let Rail (r : ℝ) := range (fun s : ℝ => π (P • fermiPoint r s))
    let Different (i : ι) := ∀ a : Γ, ((a⁻¹ * δ i * a : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))
    (∀ i, Disjoint (fixed i).trace (range (π ∘ q))) →
    (∀ r ∈ B, |r| < ρ ∧ Rail r ⊆ interior (imageDomain Γ C) ∧
      Disjoint (range (π ∘ q)) (Rail r)) →
    (∀ i, Different i → ∀ r ∈ B, Disjoint (fixed i).trace (Rail r)) →
    (∀ i, Different i ∨ ∃ r ∈ B, (δ i = γ ∨ δ i = γ⁻¹) ∧
      ∀ t : unitInterval, (originalFermiSecantChart P (Lδ i t)).im = r) →
    ∃ (R : ℝ) (M : CompactCutIsotopy Γ C) (w : ℝ → ℍ),
      |R| < ρ ∧ R ∉ B ∧ (∀ t, w t = M.coverLift (1,q t)) ∧ (∀ t, w (t+1) = γ • w t) ∧
      ContDiff ℝ ∞ (fun t => (w t : ℂ)) ∧ (∀ t, deriv (fun x => (w x : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ w) (Ico (0 : ℝ) 1) ∧ range w = range (fun s : ℝ => P • fermiPoint R s) ∧
      ∀ i (t : unitInterval) x, π x ∈ (fixed i).trace → M.coverLift (t,x) = x := by
  dsimp only
  intro hFixedq hPrior hOther hCompanion
  obtain ⟨R,M,w,_,hR,hFresh,hMove,hDeckW,hw,hwReg,hwSimple,hRange,hFix⟩ :=
    exists_actual_next_fermi_parallel_in_allowed_gap Δ F z hz γ hγ q hq hReg hSimple hDeck hInterior
      fixed hNonNull δ Lδ hLiftδ hEndδ ρ hρ B hB univ isOpen_univ (subset_univ _)
      hFixedq hPrior hOther hCompanion
  exact ⟨R,M,w,hR,hFresh,hMove,hDeckW,hw,hwReg,hwSimple,hRange,hFix⟩

end WP.Spectral.RelativeGeodesic
