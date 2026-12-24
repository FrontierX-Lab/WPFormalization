import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.StockPantsCollarRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualRetainedPantsEndCoordinates

/-! The original retained pair of pants admits independent rotations of
all its actual physical boundary circles, keeping the cusp ends fixed. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableBoundary
open WP.Topology.RetainedPantsChart
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open FiniteCut.OriginalBD FiniteCut.PhysicalCuspLabels FiniteCut.CuspPush
open WP.Geometry.HyperbolicCusps
open LeanEval.Topology.ClassificationOfSurfaces

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "S" => ConvexDomain.boundary Γ C
local notation "B" => borderedGeometry Δ F z hz hf hs hd
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "J" => markedIndex Δ F z
local notation "r" => markedPeriod Δ F hs hd z hz
local notation "m" => markedCircleMap Δ F hs hd z hz hf
local notation "neck" => neckSet Δ F z hz hf hs hd

/-- The actual retained closed core has the directly prescribed real
phase changes at each physical cuff. The actual cusp necks remain fixed. -/
theorem exists_actual_pants_core_collar_retwist_isotopy
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3) :
    ∃ V : Set Ke, IsOpen V ∧ V.Nonempty ∧ Disjoint V neck ∧
      ∀ u : ConnectedComponents S → ℝ, ∃ H : unitInterval → Ke ≃ₜ Ke,
        Continuous (fun p : unitInterval × Ke => H p.1 p.2) ∧
        (∀ p, H 0 p = p) ∧ (∀ b p, p ∈ V → H b p = p) ∧
        ∀ (b : unitInterval) (i : J) (t : AddCircle (r i)),
          H b (m ⟨i,t⟩) =
            m ⟨i,t + ((b.val * Sum.elim u (fun _ => 0) i : ℝ) : AddCircle (r i))⟩ := by
  have hvalid : 1 ≤ 0 ∨ 1 ≤ 3 := Or.inr (by decide)
  obtain ⟨_,n,U,hFree,_,hm,_⟩ := borderedGeometry_genus_semantics Δ F z hz hf hs hd
  have hN : n = 3 := by
    change Nat.card (ParabolicCuspClass Γ) + Nat.card (ConnectedComponents S) = 3 at hB
    exact hm.trans ((Nat.add_comm _ _).trans hB)
  have hStock : Nonempty (PairModel Ke (markedCoreBoundary Δ F hs hd z hz hf) 0 3) := by
    rw [← hFree,← hN,← hG]
    exact ⟨U⟩
  obtain ⟨U⟩ := hStock
  obtain ⟨L,E,hE⟩ := actual_marked_circles_transport_along_pair Δ F hs hd z hz hf U hvalid
  let U₀ := U.homeomorph.trans (orientableModelHomeomorph 0 3 hvalid)
  let a (j : Fin 3) : AddCircle (r (L j)) ≃ₜ UnitCircle :=
    (E j).symm.trans ((freeCircleHomeomorph 0 3 hvalid j).trans (stockCollarBoundaryHomeomorph j).symm)
  have hAngular (j : Fin 3) (t : AddCircle (r (L j))) :
      U₀ (m ⟨L j,t⟩) = collarCylinder j (a j t,0) := by
    obtain ⟨w,rfl⟩ := (E j).surjective t
    rw [← stockCollarBoundaryHomeomorph_val]
    change U₀ (m ⟨L j,E j w⟩) =
      (stockCollarBoundaryHomeomorph j ((stockCollarBoundaryHomeomorph j).symm
        (freeCircleHomeomorph 0 3 hvalid j ((E j).symm (E j w))))).val
    rw [Homeomorph.apply_symm_apply,Homeomorph.symm_apply_apply]
    exact hE j w
  let V := U₀ ⁻¹' stockCollarGerm
  have hBoundary (i : J) (t : AddCircle (r i)) : ∃ j, U₀ (m ⟨i,t⟩) ∈ freeCircleSet 0 3 j := by
    obtain ⟨j,rfl⟩ := L.surjective i
    refine ⟨j,?_⟩
    rw [hAngular,← collarCylinder_at_zero]
    exact mem_range_self _
  have hV : V.Nonempty := by
    obtain ⟨p,hp⟩ := stockCollarGerm_nonempty
    exact ⟨U₀.symm p,by change U₀ (U₀.symm p) ∈ stockCollarGerm; rwa [U₀.apply_symm_apply]⟩
  have hDisjoint : Disjoint V neck := by
    apply Set.disjoint_left.mpr
    intro p hp hn
    obtain ⟨c,t,rfl⟩ := mem_iUnion.mp hn
    obtain ⟨j,hj⟩ := hBoundary (.inr c) t
    exact stockCollarGerm_avoids_freeCircle j hp hj
  refine ⟨V,stockCollarGerm_open.preimage U₀.continuous,hV,hDisjoint,?_⟩
  intro u
  obtain ⟨G,hCont,hZero,hCenter,hChange⟩ := exists_stock_pants_collar_retwist_isotopy
    (fun j => r (L j)) (fun j => Sum.elim u (fun _ => 0) (L j)) a
  let H (b : unitInterval) := U₀.trans ((G b).trans U₀.symm)
  refine ⟨H,?_,?_,?_,?_⟩
  · exact U₀.symm.continuous.comp
      (hCont.comp (continuous_fst.prodMk (U₀.continuous.comp continuous_snd)))
  · intro p
    change U₀.symm (G 0 (U₀ p)) = p
    rw [hZero,Homeomorph.symm_apply_apply]
  · intro b p hp
    change U₀.symm (G b (U₀ p)) = p
    rw [hCenter b _ hp,Homeomorph.symm_apply_apply]
  · intro b i t
    obtain ⟨j,rfl⟩ := L.surjective i
    apply U₀.injective
    change U₀ (U₀.symm (G b (U₀ (m ⟨L j,t⟩)))) = _
    simp only [Homeomorph.apply_symm_apply,hAngular]
    exact hChange b j t

theorem exists_actual_pants_core_collar_retwists_relative
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3) :
    ∃ V : Set Ke, IsOpen V ∧ V.Nonempty ∧ Disjoint V neck ∧
      ∀ u : ConnectedComponents S → ℝ, ∃ H : Ke ≃ₜ Ke, (∀ p ∈ V, H p = p) ∧
        ∀ (i : J) (t : AddCircle (r i)),
          H (m ⟨i,t⟩) = m ⟨i,t + ((Sum.elim u (fun _ => 0) i : ℝ) : AddCircle (r i))⟩ := by
  obtain ⟨V,hO,hN,hD,hFamily⟩ := exists_actual_pants_core_collar_retwist_isotopy Δ F z hz hf hs hd hG hB
  refine ⟨V,hO,hN,hD,fun u => ?_⟩
  obtain ⟨H,_,_,hFix,hAngle⟩ := hFamily u
  refine ⟨H 1,hFix 1,fun i t => ?_⟩
  have hOne : (1 : unitInterval).val = (1 : ℝ) := rfl
  simpa only [hOne,one_mul] using hAngle 1 i t

theorem exists_actual_pants_core_collar_retwists
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (u : ConnectedComponents S → ℝ) :
    ∃ H : Ke ≃ₜ Ke, ∀ (i : J) (t : AddCircle (r i)),
      H (m ⟨i,t⟩) = m ⟨i,t + ((Sum.elim u (fun _ => 0) i : ℝ) : AddCircle (r i))⟩ := by
  obtain ⟨_,_,_,_,hFamily⟩ := exists_actual_pants_core_collar_retwists_relative Δ F z hz hf hs hd hG hB
  obtain ⟨G,_,h⟩ := hFamily u
  exact ⟨G,h⟩

/-- Relative collar retwist on the full actual finite-cut pair of pants.
Each stated boundary point uses the original primitive physical period. -/
theorem exists_actual_pants_collar_retwist_isotopy
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3) :
    ∃ W : Set (Space Γ C), IsOpen W ∧ W.Nonempty ∧
      ∀ u : ConnectedComponents S → ℝ, ∃ H : unitInterval → (Space Γ C ≃ₜ Space Γ C),
        Continuous (fun p : unitInterval × Space Γ C => H p.1 p.2) ∧
        (∀ p, H 0 p = p) ∧ (∀ b p, p ∈ W → H b p = p) ∧
        ∀ (b : unitInterval) (k : ConnectedComponents S)
          (t : AddCircle (physicalPeriod Δ F hs hd z hz k)),
          H b (physicalCircle Δ F hs hd z hz k t).val.val =
            (physicalCircle Δ F hs hd z hz k
              (t + ((b.val * u k : ℝ) : AddCircle (physicalPeriod Δ F hs hd z hz k)))).val.val := by
  obtain ⟨V,hVO,hV,hDisjoint,hFamily⟩ := exists_actual_pants_core_collar_retwist_isotopy Δ F z hz hf hs hd hG hB
  obtain ⟨_,_,_,P,_,hFix,_⟩ := exists_original_neck_push Δ F z hz hf hs hd
  let W := (fun q : Space Γ C => (P q).val) ⁻¹' V
  have hW : W.Nonempty := by
    obtain ⟨p,hp⟩ := hV
    let q : ↥((neck)ᶜ) := ⟨p,fun hn => Set.disjoint_left.mp hDisjoint hp hn⟩
    refine ⟨P.symm q,?_⟩
    change (P (P.symm q)).val ∈ V
    rw [P.apply_symm_apply]
    exact hp
  refine ⟨W,hVO.preimage (continuous_subtype_val.comp P.continuous),hW,?_⟩
  intro u
  obtain ⟨G,hCont,hZero,hCenter,hChange⟩ := hFamily u
  have hNeckFix (b : unitInterval) (p : Ke) (hp : p ∈ neck) : G b p = p := by
    obtain ⟨c,t,rfl⟩ := mem_iUnion.mp hp
    have h := hChange b (.inr c) t
    change G b (coreNeck Δ F hs hd z hz hf c t) =
      coreNeck Δ F hs hd z hz hf c (t+((b.val * 0 : ℝ) : AddCircle (cuspClassShift Γ c))) at h
    simpa only [mul_zero,AddCircle.coe_zero,add_zero] using h
  have hN (b : unitInterval) (p : Ke) : p ∈ neck ↔ G b p ∈ neck := by
    constructor
    · intro hp
      rwa [hNeckFix b p hp]
    · intro hp
      have h := (G b).injective (hNeckFix b (G b p) hp).symm
      exact h.symm ▸ hp
  let Q (b : unitInterval) : ↥((neck)ᶜ) ≃ₜ ↥((neck)ᶜ) :=
    (G b).subtype (fun p => not_congr (hN b p))
  let H (b : unitInterval) := P.trans ((Q b).trans P.symm)
  refine ⟨H,?_,?_,?_,?_⟩
  · let A (p : unitInterval × Space Γ C) : ↥((neck)ᶜ) :=
      ⟨G p.1 (P p.2).val,(not_congr (hN p.1 (P p.2).val)).mp (P p.2).property⟩
    have hA : Continuous A := (hCont.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (P.continuous.comp continuous_snd)))).subtype_mk _
    exact P.symm.continuous.comp hA
  · intro p
    apply P.injective
    change P (P.symm (Q 0 (P p))) = P p
    rw [P.apply_symm_apply]
    exact Subtype.ext (hZero _)
  · intro b p hp
    apply P.injective
    change P (P.symm (Q b (P p))) = P p
    rw [P.apply_symm_apply]
    exact Subtype.ext (hCenter b _ hp)
  intro b k t
  have hP (w : AddCircle (physicalPeriod Δ F hs hd z hz k)) :
      (P (physicalCircle Δ F hs hd z hz k w).val.val).val = m ⟨.inl k,w⟩ := by
    apply Subtype.ext
    exact hFix _ (physicalCircle Δ F hs hd z hz k w).val.property
  apply P.injective
  change P (P.symm (Q b (P (physicalCircle Δ F hs hd z hz k t).val.val))) = _
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  change G b ((P (physicalCircle Δ F hs hd z hz k t).val.val).val) = _
  rw [hP,hP]
  exact hChange b (.inl k) t

theorem exists_actual_pants_collar_retwists_relative
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3) :
    ∃ W : Set (Space Γ C), IsOpen W ∧ W.Nonempty ∧
      ∀ u : ConnectedComponents S → ℝ, ∃ H : Space Γ C ≃ₜ Space Γ C,
        (∀ p ∈ W, H p = p) ∧
        ∀ (k : ConnectedComponents S) (t : AddCircle (physicalPeriod Δ F hs hd z hz k)),
          H (physicalCircle Δ F hs hd z hz k t).val.val =
            (physicalCircle Δ F hs hd z hz k (t + (u k : AddCircle (physicalPeriod Δ F hs hd z hz k)))).val.val := by
  obtain ⟨W,hO,hN,hFamily⟩ := exists_actual_pants_collar_retwist_isotopy Δ F z hz hf hs hd hG hB
  refine ⟨W,hO,hN,fun u => ?_⟩
  obtain ⟨H,_,_,hFix,hAngle⟩ := hFamily u
  refine ⟨H 1,hFix 1,fun k t => ?_⟩
  have hOne : (1 : unitInterval).val = (1 : ℝ) := rfl
  simpa only [hOne,one_mul] using hAngle 1 k t

theorem exists_actual_pants_collar_retwists
    (hG : (B).genus = 0) (hB : (B).cusps + (B).boundaries = 3)
    (u : ConnectedComponents S → ℝ) :
    ∃ H : Space Γ C ≃ₜ Space Γ C,
      ∀ (k : ConnectedComponents S) (t : AddCircle (physicalPeriod Δ F hs hd z hz k)),
        H (physicalCircle Δ F hs hd z hz k t).val.val =
          (physicalCircle Δ F hs hd z hz k (t + (u k : AddCircle (physicalPeriod Δ F hs hd z hz k)))).val.val := by
  obtain ⟨_,_,_,hFamily⟩ := exists_actual_pants_collar_retwists_relative Δ F z hz hf hs hd hG hB
  obtain ⟨H,_,h⟩ := hFamily u
  exact ⟨H,h⟩

#print axioms exists_actual_pants_core_collar_retwists
#print axioms exists_actual_pants_collar_retwists
#print axioms exists_actual_pants_core_collar_retwists_relative
#print axioms exists_actual_pants_collar_retwists_relative
#print axioms exists_actual_pants_core_collar_retwist_isotopy
#print axioms exists_actual_pants_collar_retwist_isotopy

end WP.V5.BoundaryRelabelProposal
