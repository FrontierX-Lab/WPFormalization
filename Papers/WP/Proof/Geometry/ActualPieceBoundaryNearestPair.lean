import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog
import Papers.WP.Proof.Geometry.ActualMulticurveFirstContact

/-! Attained separation of the original geodesic boundary lifts of a specified cut piece. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped MatrixGroups UpperHalfPlane

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

omit [IsCancelSMul Γ ℍ] [DiscreteTopology Γ] in
/-- The original full lifts belonging to the genuine boundary of the selected component. -/
def pieceBoundaryLiftLines : Set (Set ℍ) :=
  {L ∈ liftLines Γ F | L ⊆ frontier (pieceDomain Γ F z)}

omit [IsCancelSMul Γ ℍ] [DiscreteTopology Γ] in
/-- Deck translates within the selected component keep a lift on its actual boundary. -/
theorem pieceBoundaryLiftLines_translate (δ : pieceGroup Γ F z) {L : Set ℍ}
    (hL : L ∈ pieceBoundaryLiftLines Γ F z) :
    (fun x : ℍ => δ • x) '' L ∈ pieceBoundaryLiftLines Γ F z := by
  refine ⟨?_,?_⟩
  · obtain ⟨c,hc,g,rfl⟩ := hL.1
    let γ : Γ := ⟨δ,pieceGroup_le Γ F z δ.property⟩
    refine ⟨c,hc,γ*g,?_⟩
    change (fun x : ℍ => γ • x) '' axisLift Γ c g = axisLift Γ c (γ*g)
    unfold axisLift
    rw [image_image]
    simp only [mul_smul]
  · rintro _ ⟨x,hx,rfl⟩
    have h := hL.2 hx
    rw [← preimage_frontier (pieceGroup Γ F z) (pieceDomain Γ F z)
      (pieceDomain_invariant Γ F z)] at h ⊢
    change OrbitSurface.projection (pieceGroup Γ F z) x ∈
      frontier (imageDomain (pieceGroup Γ F z) (pieceDomain Γ F z)) at h
    change OrbitSurface.projection (pieceGroup Γ F z) (δ • x) ∈
      frontier (imageDomain (pieceGroup Γ F z) (pieceDomain Γ F z))
    rwa [OrbitSurface.projection_smul]

section

include hs hd hz

set_option maxHeartbeats 800000 in
-- Primitive period reduction uses the actual chosen signature and several coercions.
/-- Every actual boundary lift can be normalized by its own piece stabilizer
into finitely many compact primitive periods, retaining both intrinsic sides. -/
theorem exists_pieceBoundaryLift_compact_periods :
    ∃ K : Set ℍ, IsCompact K ∧
      ∀ L ∈ pieceBoundaryLiftLines Γ F z, ∀ x ∈ L, ∃ δ : pieceGroup Γ F z, δ • x ∈ K := by
  classical
  let J := range (boundaryCutLiftSignature Γ F z)
  let i (j : J) : BoundaryCutLift Γ F z := Classical.choose j.property
  have hi (j : J) : boundaryCutLiftSignature Γ F z (i j) = j.val := Classical.choose_spec j.property
  let K : Set ℍ := ⋃ j : J,
    (fun x : ℍ => (i j).val.2 • x) '' fundamentalSegment Γ (i j).val.1.val
  refine ⟨K,isCompact_iUnion (fun j => (fundamentalSegment_compact Γ (i j).val.1.val).image
    (isometry_smul ℍ ((i j).val.2 : SL(2, ℝ))).continuous),?_⟩
  intro L hL x hx
  have hFront := hL.2
  obtain ⟨c,hc,g,rfl⟩ := hL.1
  let k : BoundaryCutLift Γ F z := ⟨(⟨c,hc⟩,g),hFront⟩
  let j : J := ⟨boundaryCutLiftSignature Γ F z k,mem_range_self k⟩
  have hSig : boundaryCutLiftSignature Γ F z (i j) = boundaryCutLiftSignature Γ F z k := hi j
  have hClass : (i j).val.1 = ⟨c,hc⟩ := congrArg Prod.fst hSig
  let e := (i j).val.2
  have heFront : axisLift Γ c e ⊆ frontier (pieceDomain Γ F z) := by
    have h := (i j).property
    change axisLift Γ (i j).val.1.val e ⊆ _ at h
    rwa [hClass] at h
  have hSide : cutLiftSide Γ z c g = cutLiftSide Γ z c e := by
    have h := congrArg Prod.snd hSig
    change cutLiftSide Γ z (i j).val.1.val e = cutLiftSide Γ z c g at h
    rw [hClass] at h
    exact h.symm
  have hMove := cutLift_same_side_mem_pieceStabilizer Γ F hs hd z hz c hc g e hFront heFront hSide
  obtain ⟨t,ht⟩ := (mem_axisLift Γ c g x).mp hx
  obtain ⟨r,n,hr,hTr⟩ := axis_period_reduction Γ c t
  let a : Γ := (deckEquiv Γ).symm (Classes.representative Γ c).deck
  let q : Γ := cutLiftGenerator Γ c e
  have hq : q ∈ pieceStabilizer Γ F z :=
    cutLiftGenerator_mem_pieceStabilizer Γ F hs hd z hz c hc e heFront
  let δ : Γ := q ^ (-n) * (e * g⁻¹)
  have hδ : δ ∈ pieceStabilizer Γ F z :=
    (pieceStabilizer Γ F z).mul_mem ((pieceStabilizer Γ F z).zpow_mem hq _) hMove
  have hδEq : δ * (g * a ^ n) = e := by
    have hqEq : q = e * a * e⁻¹ := rfl
    dsimp only [δ]
    rw [hqEq,show (e*a*e⁻¹)^(-n) = e*a^(-n)*e⁻¹ from
      (map_zpow (MulAut.conj e) a (-n)).symm]
    simp only [zpow_neg]
    group
  have hxEq : x = (g * a ^ n) • (Classes.representative Γ c).axis r := by
    rw [mul_smul,← hTr]
    exact ht.symm
  refine ⟨⟨δ,Subgroup.mem_map.mpr ⟨δ,hδ,rfl⟩⟩,mem_iUnion.mpr ⟨j,?_⟩⟩
  change δ • x ∈ (fun w : ℍ => e • w) '' fundamentalSegment Γ (i j).val.1.val
  rw [hxEq,← mul_smul,hδEq,hClass]
  exact mem_image_of_mem _ ⟨r,⟨hr.1,hr.2.le⟩,rfl⟩

set_option maxHeartbeats 900000 in
-- The finite compact product is indexed by two distinct actual lift families.
/-- In the same specified cut piece, any two genuine boundary lifts give an
attained positive minimum over all distinct original lifts on that piece. -/
theorem exists_actual_closest_distinct_piece_boundary_lift_pair
    (hPair : ∃ L ∈ pieceBoundaryLiftLines Γ F z, ∃ M ∈ pieceBoundaryLiftLines Γ F z, L ≠ M) :
    ∃ L ∈ pieceBoundaryLiftLines Γ F z, ∃ M ∈ pieceBoundaryLiftLines Γ F z, L ≠ M ∧
      ∃ x ∈ L, ∃ y ∈ M, 0 < dist x y ∧
        ∀ A ∈ pieceBoundaryLiftLines Γ F z, ∀ B ∈ pieceBoundaryLiftLines Γ F z, A ≠ B →
          ∀ a ∈ A, ∀ b ∈ B, dist x y ≤ dist a b := by
  classical
  obtain ⟨K,hK,hKperiod⟩ := exists_pieceBoundaryLift_compact_periods Γ F hs hd z hz
  obtain ⟨L,hL,M,hM,hLM⟩ := hPair
  have hNon (U : Set ℍ) (hU : U ∈ pieceBoundaryLiftLines Γ F z) : U.Nonempty := by
    obtain ⟨c,_,g,rfl⟩ := hU.1
    exact ⟨_,(mem_axisLift Γ c g _).mpr ⟨0,rfl⟩⟩
  obtain ⟨x,hx⟩ := hNon L hL
  obtain ⟨y,hy⟩ := hNon M hM
  obtain ⟨C,_,hC⟩ := hK.isBounded.subset_closedBall_lt 0 UpperHalfPlane.I
  let R := dist x y
  let D := closedBall UpperHalfPlane.I (C+R)
  let T (U : Set ℍ) := {V : Set ℍ | V ∈ pieceBoundaryLiftLines Γ F z ∧ (V ∩ U).Nonempty}
  have hFinite (U : Set ℍ) (hU : IsCompact U) : Finite (T U) :=
    ((finite_lifts_meeting_compact Γ F U hU).subset (fun _ h => ⟨h.1.1,h.2⟩)).to_subtype
  let : Finite (T K) := hFinite K hK
  let : Finite (T D) := hFinite D (isCompact_closedBall _ _)
  let J := {j : (T K) × (T D) // j.1.val ≠ j.2.val}
  let W : Set (ℍ × ℍ) := ⋃ j : J, (j.val.1.val ∩ K) ×ˢ (j.val.2.val ∩ D)
  have hClosed (V : Set ℍ) (hV : V ∈ pieceBoundaryLiftLines Γ F z) : IsClosed V := by
    obtain ⟨c,_,g,rfl⟩ := hV.1
    exact axisLift_closed Γ c g
  have hCompact : IsCompact W := isCompact_iUnion fun (j : J) =>
    (hK.inter_left (hClosed _ j.val.1.property.1)).prod
      ((isCompact_closedBall _ _).inter_left (hClosed _ j.val.2.property.1))
  have hNorm {A B : Set ℍ} (hA : A ∈ pieceBoundaryLiftLines Γ F z)
      (hB : B ∈ pieceBoundaryLiftLines Γ F z) (hNe : A ≠ B)
      {a b : ℍ} (ha : a ∈ A) (hb : b ∈ B) (hR : dist a b ≤ R) :
      ∃ p ∈ W, dist p.1 p.2 = dist a b := by
    obtain ⟨δ,hδ⟩ := hKperiod A hA a ha
    let A' : Set ℍ := (fun w : ℍ => δ • w) '' A
    let B' : Set ℍ := (fun w : ℍ => δ • w) '' B
    have hA' := pieceBoundaryLiftLines_translate Γ F z δ hA
    have hB' := pieceBoundaryLiftLines_translate Γ F z δ hB
    have hIso : Isometry (fun w : ℍ => δ • w) := isometry_smul ℍ (δ : SL(2, ℝ))
    have he : dist (δ • a) (δ • b) = dist a b := hIso.dist_eq a b
    have hNe' : A' ≠ B' := fun h' => hNe (hIso.injective.image_injective h')
    have hbD : δ • b ∈ D := by
      have haC := mem_closedBall.mp (hC hδ)
      apply mem_closedBall.mpr
      have h := dist_triangle (δ • b) (δ • a) UpperHalfPlane.I
      rw [dist_comm (δ • b) (δ • a),he] at h
      linarith only [haC,h,hR]
    have ha' : δ • a ∈ A' := mem_image_of_mem _ ha
    have hb' : δ • b ∈ B' := mem_image_of_mem _ hb
    exact ⟨(δ • a,δ • b),mem_iUnion.mpr
      ⟨⟨(⟨A',hA',δ • a,ha',hδ⟩,⟨B',hB',δ • b,hb',hbD⟩),hNe'⟩,⟨ha',hδ⟩,⟨hb',hbD⟩⟩,he⟩
  obtain ⟨q,hq,hqEq⟩ := hNorm hL hM hLM hx hy le_rfl
  obtain ⟨p,hp,hMin⟩ := hCompact.exists_isMinOn ⟨q,hq⟩
    (continuous_fst.dist continuous_snd).continuousOn
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  have hDis := liftLines_pairwise_disjoint Γ F hs hd j.val.1.property.1.1
    j.val.2.property.1.1 j.property
  have hPos : 0 < dist p.1 p.2 := dist_pos.mpr
    (fun heq => disjoint_left.mp hDis hj.1.1 (heq.symm ▸ hj.2.1))
  refine ⟨j.val.1.val,j.val.1.property.1,j.val.2.val,j.val.2.property.1,j.property,
    p.1,hj.1.1,p.2,hj.2.1,hPos,?_⟩
  intro A hA B hB hNe a ha b hb
  by_cases hR : dist a b ≤ R
  · obtain ⟨p',hp',he⟩ := hNorm hA hB hNe ha hb hR
    exact (hMin hp').trans_eq he
  · exact ((hMin hq).trans_eq hqEq).trans (le_of_not_ge hR)

end

omit [DiscreteTopology ↥Γ] in
include hs in
/-- A noncyclic actual piece with an original boundary lift has two distinct
original boundary lifts. All stabilizers used here are the genuine piece stabilizers. -/
theorem exists_distinct_piece_boundary_lifts_of_noncyclic
    (hNC : ¬ IsCyclic (pieceGroup Γ F z)) (hNon : (pieceBoundaryLiftLines Γ F z).Nonempty) :
    ∃ L ∈ pieceBoundaryLiftLines Γ F z, ∃ M ∈ pieceBoundaryLiftLines Γ F z, L ≠ M := by
  classical
  obtain ⟨L,hL⟩ := hNon
  obtain ⟨c,hc,g,rfl⟩ := hL.1
  have hTranslate (ν θ : Γ) : (fun x : ℍ => ν • x) '' axisLift Γ c θ = axisLift Γ c (ν*θ) := by
    unfold axisLift
    rw [image_image]
    simp only [mul_smul]
  have hExists : ∃ δ : pieceGroup Γ F z, (fun x : ℍ => δ • x) '' axisLift Γ c g ≠
      axisLift Γ c g := by
    by_contra! hAll
    apply hNC
    apply Subgroup.isCyclic_of_le (H' := Subgroup.zpowers (cutLiftGenerator Γ c g : SL(2, ℝ)))
    intro d hd
    let δ : pieceGroup Γ F z := ⟨d,hd⟩
    let ν : Γ := ⟨d,pieceGroup_le Γ F z hd⟩
    have hAxis : axisLift Γ c (ν*g) = axisLift Γ c g := (hTranslate ν g).symm.trans (hAll δ)
    have hConj := congrArg (fun U : Set ℍ => (fun x : ℍ => g⁻¹ • x) '' U) hAxis
    change (fun x : ℍ => g⁻¹ • x) '' axisLift Γ c (ν*g) =
      (fun x : ℍ => g⁻¹ • x) '' axisLift Γ c g at hConj
    rw [hTranslate,hTranslate,inv_mul_cancel] at hConj
    obtain ⟨n,hn⟩ := (axisLift_eq_original_iff_mem_primitive_period Γ c (hs c hc)
      (g⁻¹ * (ν*g))).mp hConj
    let a : Γ := (deckEquiv Γ).symm (Classes.representative Γ c).deck
    have hn' : a ^ n = g⁻¹ * (ν*g) := hn
    have hzpow : cutLiftGenerator Γ c g ^ n = ν := by
      change ((MulAut.conj g) a) ^ n = ν
      rw [← map_zpow,hn']
      change g * (g⁻¹ * (ν*g)) * g⁻¹ = ν
      group
    have hzpow' := congrArg (fun v : Γ => (v : SL(2, ℝ))) hzpow
    exact ⟨n,by simpa only [Subgroup.coe_zpow] using hzpow'⟩
  obtain ⟨δ,hδ⟩ := hExists
  exact ⟨_,pieceBoundaryLiftLines_translate Γ F z δ hL,_,hL,hδ⟩

end WP.Geometry.HyperbolicModel.FiniteCut
