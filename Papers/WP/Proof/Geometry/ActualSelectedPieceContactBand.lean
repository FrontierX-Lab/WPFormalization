import Papers.WP.Proof.Geometry.ActualPieceBoundaryNearestPair
import Papers.WP.Proof.Geometry.ActualCutNegativeHalf.ActualClosedFermiBandArea
import Papers.WP.Proof.Geometry.ActualBoundaryBandAtContact

/-! Below the selected component's first boundary contact, signed original
Fermi bands embed and the actual finite area controls their limiting fronts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.Classification Axial.CyclicCoordinates
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] [DiscreteTopology Γ]
variable (F : Finset (Classes.Primitive Γ))
variable (hs : ∀ c ∈ F,
  InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
variable (z : ℍ) (hz : z ∈ cutOpen Γ F)

local notation "Π" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "S" => pieceBoundaryLiftLines Γ F z

omit [DiscreteTopology ↥Γ] [IsCancelSMul ↥Γ ℍ] in
private theorem pieceBoundaryLift_nonempty {L : Set ℍ} (hL : L ∈ S) : L.Nonempty := by
  obtain ⟨c,_,g,rfl⟩ := hL.1
  exact ⟨_,(mem_axisLift Γ c g _).mpr ⟨0,rfl⟩⟩

omit [DiscreteTopology ↥Γ] [IsCancelSMul ↥Γ ℍ] in
/-- Distinct actual boundary lifts have disjoint open tubes before their contact limit. -/
theorem pieceBoundaryLift_openTubes_disjoint (R : ℝ)
    (hMin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, 2 * R ≤ dist x y)
    {A B : Set ℍ} (hA : A ∈ S) (hB : B ∈ S) (hne : A ≠ B) :
    Disjoint {x : ℍ | infDist x A < R} {x : ℍ | infDist x B < R} := by
  refine disjoint_left.mpr ?_
  intro p hp hq
  obtain ⟨x,hx,hxp⟩ := (Metric.infDist_lt_iff (pieceBoundaryLift_nonempty Γ F z hA)).mp hp
  obtain ⟨y,hy,hyp⟩ := (Metric.infDist_lt_iff (pieceBoundaryLift_nonempty Γ F z hB)).mp hq
  have hNear := dist_triangle x p y
  rw [dist_comm x p] at hNear
  linarith only [hNear,hxp,hyp,hMin A hA B hB hne x hx y hy]

section

include hs

omit [DiscreteTopology ↥Γ] in
private theorem cutLift_translate_eq_imp_period (c : Classes.Primitive Γ) (hc : c ∈ F)
    (g : Γ) (δ : Π)
    (hδ : (fun x : ℍ => δ • x) '' axisLift Γ c g = axisLift Γ c g) :
    (δ : SL(2, ℝ)) ∈ Subgroup.zpowers (cutLiftGenerator Γ c g : SL(2, ℝ)) := by
  let ν : Γ := ⟨δ,pieceGroup_le Γ F z δ.property⟩
  have hMove (α β : Γ) : (fun x : ℍ => α • x) '' axisLift Γ c β = axisLift Γ c (α*β) := by
    unfold axisLift
    rw [image_image]
    simp only [mul_smul]
  have hAxis : axisLift Γ c (ν*g) = axisLift Γ c g := (hMove ν g).symm.trans hδ
  have hConj := congrArg (fun U : Set ℍ => (fun x : ℍ => g⁻¹ • x) '' U) hAxis
  change (fun x : ℍ => g⁻¹ • x) '' axisLift Γ c (ν*g) =
    (fun x : ℍ => g⁻¹ • x) '' axisLift Γ c g at hConj
  rw [hMove,hMove,inv_mul_cancel] at hConj
  obtain ⟨n,hn⟩ := (axisLift_eq_original_iff_mem_primitive_period Γ c (hs c hc)
    (g⁻¹ * (ν*g))).mp hConj
  let a : Γ := (deckEquiv Γ).symm (Classes.representative Γ c).deck
  have hn' : a ^ n = g⁻¹ * (ν*g) := hn
  have hzpow : cutLiftGenerator Γ c g ^ n = ν := by
    change ((MulAut.conj g) a) ^ n = ν
    rw [← map_zpow,hn']
    change g * (g⁻¹ * (ν*g)) * g⁻¹ = ν
    group
  have h := congrArg (fun v : Γ => (v : SL(2, ℝ))) hzpow
  exact ⟨n,by simpa only [Subgroup.coe_zpow] using h⟩

omit [DiscreteTopology ↥Γ] in
/-- The original single angular period embeds on every signed radial band
strictly inside the actual separation radius of the selected component. -/
theorem pieceBoundaryLift_signedRadialCell_injective
    (R : ℝ) (hMin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, 2 * R ≤ dist x y)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (g : Γ) (hFront : axisLift Γ c g ⊆ frontier C)
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hGen : A = (cutLiftGenerator Γ c g : SL(2, ℝ)))
    (hAxis : range (hyperbolicAxis A hA) = axisLift Γ c g)
    (lo hi : ℝ) (hRad : ∀ t ∈ Icc lo hi, |t| < R) :
    InjOn (OrbitSurface.projection Π)
      ((axialFermiChart A hA).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)) := by
  let L := axisLift Γ c g
  have hL : L ∈ S := ⟨⟨c,hc,g,rfl⟩,hFront⟩
  let E := (axialFermiChart A hA).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)
  have hTube {x : ℍ} (hx : x ∈ E) : infDist x L < R := by
    obtain ⟨p,hp,rfl⟩ := hx
    change infDist ((axialFermiChart A hA).symm p) (axisLift Γ c g) < R
    rw [← hAxis,actual_upstairs_distance_Fermi,Homeomorph.apply_symm_apply]
    exact hRad p.1 hp.1
  have hCell : E ⊆ axialFermiPeriodCell A hA (lo-1) (hi+1) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨p,⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,hp.2⟩,rfl⟩
  intro x hx y hy he
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Π _ _).mp he
  let T := (fun w : ℍ => δ • w) '' L
  have hT : T ∈ S := pieceBoundaryLiftLines_translate Γ F z δ hL
  have hyT : infDist y T < R := by
    rw [← hδ]
    exact (infDist_image (isometry_smul ℍ (δ : SL(2, ℝ))) (x := x) (t := L)).trans_lt (hTube hx)
  have hEq : T = L := by
    by_contra hne
    exact disjoint_left.mp (pieceBoundaryLift_openTubes_disjoint Γ F z R hMin hT hL hne)
      (show y ∈ {w : ℍ | infDist w T < R} from hyT) (hTube hy)
  have hn := cutLift_translate_eq_imp_period Γ F hs z c hc g δ hEq
  rw [← hGen] at hn
  have hp : OrbitSurface.projection (Subgroup.zpowers A) x =
      OrbitSurface.projection (Subgroup.zpowers A) y :=
    (OrbitSurface.projection_eq_iff (Subgroup.zpowers A) _ _).mpr ⟨⟨δ,hn⟩,hδ⟩
  exact axialFermiPeriodCell_projection_injective A hA (lo-1) (hi+1) (hCell hx) (hCell hy) hp

end

section

include hs hd hz

set_option maxHeartbeats 800000 in
-- A small actual witness fixes the inward half; connected radial strips keep it up to contact.
private theorem exists_inward_closedRadialStrip
    (R r : ℝ) (hr : 0 < r) (hrR : r < R)
    (hMin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, 2 * R ≤ dist x y)
    (L : Set ℍ) (hL : L ∈ S) (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hAxis : range (hyperbolicAxis A hA) = L) :
    ∃ lo hi : ℝ, (lo = 0 ∧ hi = r ∨ lo = -r ∧ hi = 0) ∧
      (axialFermiChart A hA).symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ C := by
  let e := axialFermiChart A hA
  let U := {x : ℍ | (e x).1 ∈ Ioo (-r) r}
  have hU : IsOpen U := isOpen_Ioo.preimage (continuous_fst.comp e.continuous)
  let x := hyperbolicAxis A hA 0
  have hx : x ∈ L := hAxis ▸ mem_range_self 0
  have hxCoord : (e x).1 = 0 := by
    have h := infDist_zero_of_mem hx
    rw [← hAxis,actual_upstairs_distance_Fermi] at h
    exact abs_eq_zero.mp h
  have hxU : x ∈ U := by
    change (e x).1 ∈ Ioo (-r) r
    rw [hxCoord]
    exact ⟨neg_lt_zero.mpr hr,hr⟩
  obtain ⟨w,hwU,hwComp⟩ := mem_closure_iff.mp
    ((pieceDomain_closed Γ F z).frontier_subset (hL.2 hx)) U hU hxU
  have hw : w ∈ interior C := component_subset_interior_domain Γ F z hwComp
  have hDist (x : ℍ) : infDist x L = |(e x).1| := by
    rw [← hAxis,actual_upstairs_distance_Fermi]
  have hwne : (e w).1 ≠ 0 := by
    intro h
    have hZero : infDist w L = 0 := by rw [hDist,h,abs_zero]
    have hLC : IsClosed L := by
      obtain ⟨c,_,g,rfl⟩ := hL.1
      exact axisLift_closed Γ c g
    have hwL := (hLC.mem_iff_infDist_zero (pieceBoundaryLift_nonempty Γ F z hL)).mpr hZero
    exact (hL.2 hwL).2 hw
  have hClosed (lo hi : ℝ) (hlen : lo < hi)
      (hRad : ∀ t ∈ Ioo lo hi, t ≠ 0 ∧ |t| < R) (hW : (e w).1 ∈ Ioo lo hi) :
      e.symm '' (Icc lo hi ×ˢ (univ : Set ℝ)) ⊆ C := by
    let V := e.symm '' (Ioo lo hi ×ˢ (univ : Set ℝ))
    have hV : IsPreconnected V := (isPreconnected_Ioo.prod isPreconnected_univ).image
      e.symm e.symm.continuous.continuousOn
    have hWin : w ∈ V := ⟨e w,⟨hW,mem_univ _⟩,e.symm_apply_apply w⟩
    have hAvoid : Disjoint V (frontier C) := by
      refine disjoint_left.mpr ?_
      rintro p ⟨q,hq,rfl⟩ hp
      have hCut := pieceDomain_frontier_subset_cut Γ F z hz hp
      rw [upstairsCut_eq_union] at hCut
      obtain ⟨M,hM⟩ := mem_iUnion.mp hCut
      obtain ⟨hM,hpM⟩ := mem_iUnion.mp hM
      have hM' : M ∈ S := by
        obtain ⟨c,hc,g,rfl⟩ := hM
        exact ⟨⟨c,hc,g,rfl⟩,cut_lift_whole_frontier Γ F hs hd z hz c hc g _ hpM hp⟩
      have hRad' := hRad q.1 hq.1
      have hEq : infDist (e.symm q) L = |q.1| := by rw [hDist,e.apply_symm_apply]
      by_cases hLM : L = M
      · have hz : infDist (e.symm q) L = 0 := infDist_zero_of_mem (hLM ▸ hpM)
        exact hRad'.1 (abs_eq_zero.mp (hEq.symm.trans hz))
      · have hTubeL : infDist (e.symm q) L < R := hEq.trans_lt hRad'.2
        have hTubeM : infDist (e.symm q) M < R := by
          rw [infDist_zero_of_mem hpM]
          exact hr.trans hrR
        exact disjoint_left.mp (pieceBoundaryLift_openTubes_disjoint Γ F z R hMin hL hM' hLM)
          (show e.symm q ∈ {u : ℍ | infDist u L < R} from hTubeL) hTubeM
    have hCover : V ⊆ interior C ∪ Cᶜ := by
      intro p hp
      by_cases hpC : p ∈ C
      · apply mem_union_left
        by_contra h
        exact disjoint_left.mp hAvoid hp ((mem_frontier_iff_notMem_interior hpC).mpr h)
      · exact mem_union_right _ hpC
    have hDis : Disjoint (interior C) Cᶜ := disjoint_compl_right.mono_left interior_subset
    rcases hV.subset_or_subset isOpen_interior (pieceDomain_closed Γ F z).isOpen_compl hDis hCover
      with hInside | hOutside
    · rw [← closure_Ioo hlen.ne,← closure_univ,← closure_prod_eq,e.symm.image_closure]
      exact closure_minimal (hInside.trans interior_subset) (pieceDomain_closed Γ F z)
    · exact (hOutside hWin (interior_subset hw)).elim
  change (e w).1 ∈ Ioo (-r) r at hwU
  rcases lt_or_gt_of_ne hwne with hneg | hpos
  · refine ⟨-r,0,Or.inr ⟨rfl,rfl⟩,hClosed _ _ (neg_lt_zero.mpr hr) ?_ ⟨hwU.1,hneg⟩⟩
    intro t ht
    exact ⟨ht.2.ne,by rw [abs_of_neg ht.2]; linarith only [ht.1,hrR]⟩
  · refine ⟨0,r,Or.inl ⟨rfl,rfl⟩,hClosed _ _ hr ?_ ⟨hpos,hwU.2⟩⟩
    intro t ht
    exact ⟨ht.1.ne',by rw [abs_of_pos ht.1]; exact ht.2.trans hrR⟩

/-- At the actual first boundary contact in a selected component, the
physical outer length is bounded by the component area plus the original cuff. -/
theorem selected_piece_contact_front_length_le_area
    (R : ℝ) (hR : 0 < R)
    (hMin : ∀ A ∈ S, ∀ B ∈ S, A ≠ B → ∀ x ∈ A, ∀ y ∈ B, 2 * R ≤ dist x y)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (g : Γ) (hFront : axisLift Γ c g ⊆ frontier C)
    (hFinite : OrbitSurface.area Π (imageDomain Π C) ≠ ⊤) :
    Classes.length Γ c * Real.cosh R ≤
      (OrbitSurface.area Π (imageDomain Π C)).toReal + Classes.length Γ c := by
  let q : Π := ⟨cutLiftGenerator Γ c g,cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz c hc g hFront⟩
  let u := cutLiftPrimitiveAxis Γ F hs hd z hz c hc g hFront
  have hDeck : u.deck = deckEquiv Π q := rfl
  have hQ := representedAxis_hyperbolic Π u q hDeck
  have he := representedAxis_period_eq Π u q hDeck
  change Classes.length Γ c = translationLength q at he
  have hAxis := (representedAxis_range_eq Π u q hQ hDeck).symm.trans (cutLiftAxis_range Γ c g)
  let μ := OrbitSurface.area Π (imageDomain Π C)
  let good := {r : ℝ | Classes.length Γ c * Real.sinh r ≤ μ.toReal}
  have hStep : Ioo 0 R ⊆ good := by
    intro r hr
    obtain ⟨lo,hi,hsign,hIn⟩ := exists_inward_closedRadialStrip Γ F hs hd z hz R r hr.1 hr.2
      hMin (axisLift Γ c g) ⟨⟨c,hc,g,rfl⟩,hFront⟩ q hQ hAxis
    have hLoHi : lo ≤ hi := by
      rcases hsign with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hr.1.le
      · exact neg_nonpos.mpr hr.1.le
    have hRad : ∀ t ∈ Icc lo hi, |t| < R := by
      intro t ht
      apply abs_lt.mpr
      rcases hsign with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> constructor <;>
        linarith only [ht.1,ht.2,hr.1,hr.2]
    let E := (axialFermiChart q hQ).symm '' (Icc lo hi ×ˢ Ico (0 : ℝ) 1)
    have hMeas : MeasurableSet E := (axialFermiChart q hQ).symm.measurableEmbedding
      |>.measurableSet_image.mpr (measurableSet_Icc.prod measurableSet_Ico)
    have hInj := pieceBoundaryLift_signedRadialCell_injective Γ F hs z R hMin c hc g hFront
      q hQ rfl hAxis lo hi hRad
    have hMass := OrbitSurface.area_image Π hMeas hInj
    rw [actual_closed_radial_cell_volume q hQ lo hi hLoHi] at hMass
    have hSub : E ⊆ C := fun _ h => hIn (image_mono (prod_mono_right (subset_univ _)) h)
    have hMassLe : OrbitSurface.area Π (OrbitSurface.projection Π '' E) ≤ μ :=
      measure_mono (image_mono hSub)
    have hDiff : Real.sinh hi - Real.sinh lo = Real.sinh r := by
      rcases hsign with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [Real.sinh_neg]
    rw [hMass,← he,hDiff] at hMassLe
    have h := ENNReal.toReal_mono hFinite hMassLe
    rw [ENNReal.toReal_ofReal (mul_nonneg (Classes.length_pos Γ c).le
      (Real.sinh_nonneg_iff.mpr hr.1.le))] at h
    exact h
  have hGoodClosed : IsClosed good := isClosed_le
    (continuous_const.mul Real.continuous_sinh) continuous_const
  have hAt : R ∈ closure (Ioo (0 : ℝ) R) := by
    rw [closure_Ioo hR.ne]
    exact ⟨hR.le,le_rfl⟩
  have hLim := closure_minimal hStep hGoodClosed hAt
  have hCosh : Real.cosh R ≤ Real.sinh R + 1 := by
    have hExp := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hR.le)
    rw [← Real.cosh_sub_sinh] at hExp
    linarith
  calc
    Classes.length Γ c * Real.cosh R ≤ Classes.length Γ c * (Real.sinh R + 1) :=
      mul_le_mul_of_nonneg_left hCosh (Classes.length_pos Γ c).le
    _ ≤ μ.toReal + Classes.length Γ c := by
      rw [mul_add,mul_one]
      exact add_le_add hLim le_rfl

end

end WP.Geometry.HyperbolicModel.FiniteCut
