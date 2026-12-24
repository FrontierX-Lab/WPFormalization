import Papers.WP.Proof.Geometry.ActualSelectedPieceFermiSeamReadout
import Papers.WP.Proof.Geometry.ActualReturningContactGenerators
import Papers.WP.Proof.Geometry.ActualContactReturningMotion
import Papers.WP.Proof.Geometry.ActualContactSpineFrontBudget
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! The true original shortest connector yields an actual collared spine
whose complete straightened frontier obeys the selected physical area
budget. Both returning and connecting contacts use their original lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain CompleteFiniteType Axial Axial.Classification
open Axial.CyclicCoordinates
open WP.External.HyperbolicPacking WP.External.ShortRegularNeighborhoodGeometry
open WP.Critical.ShortConfiguration
open WP.V5.Stage1.CoreDoubleSeam WP.V5.Stage1.CompactCoreBoundary
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.LeafNeighborhood WP.V5.Stage1.SourceLoops
open WP.V5.Stage1.FinitePrimitive WP.V5.Stage1.SupportRelativeCandidate
open WP.V5.Stage1.CarrierMonodromy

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
local notation "hI" => pieceDomain_invariant Γ F z
local notation "hC" => pieceDomain_closed Γ F z
local notation "hK" => pieceDomain_geodesicallyConvex Γ F z
local notation "hG" => pieceDomain_locallyGeodesicBoundary Γ F hs hd z hz
local notation "hZ" => component_subset_interior_domain Γ F z (mem_cutComponent Γ F z hz)
local notation "hB" => selected_piece_boundary_isCompact Γ F hs hd z hz
local notation "E" => wallEvenSL Π C z hZ
local notation "T" => seamClasses Π C hI hC hK hG z hZ hB
local notation "π" => OrbitSurface.projection E
local notation "μ" => OrbitSurface.area Π (imageDomain Π C)

private theorem reverse_translate_contact_isometry (Q : SL(2, ℝ)) (a : ℝ → ℍ) (ha : Isometry a)
    (ell : ℝ) : Isometry (fun t => Q • a (ell-t)) := by
  apply (isometry_smul ℍ Q).comp
  apply ha.comp
  apply Isometry.of_dist_eq
  intro x y
  rw [Real.dist_eq,Real.dist_eq,show ell-x-(ell-y) = y-x by ring,abs_sub_comm]

section

include hs hd hz

set_option maxHeartbeats 1600000 in
-- Both literal waist charts are tied to the exact original matrix lifts.
/-- The original collared contact frontier has a quantitative bound in
terms of the selected area and the two collars that actually touch. -/
theorem selected_piece_contact_spine_advanced_frontier_length_with_returning_waist
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (d e : Classes.Primitive Γ) (hdF : d ∈ F) (heF : e ∈ F) (p q : Γ)
    (hA : axisLift Γ d p ⊆ frontier C) (hQ : axisLift Γ e q ⊆ frontier C)
    (hNe : axisLift Γ d p ≠ axisLift Γ e q)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hEll : 0 < ell)
    (h₀ : a 0 ∈ axisLift Γ d p) (h₁ : a ell ∈ axisLift Γ e q)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ell ≤ dist x y) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
      (pieceDomain_finite_area Γ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let L := sourceLoopStraightening B rfl (completeBorderedGeometry_originalMatrixLift E hED)
    ∃ c ∈ T, ∃ b ∈ T, ∃ j k : E,
      axisLift Γ d p = axisLift E c j ∧ axisLift Γ e q = axisLift E b k ∧
      ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
        N.support = Classes.trace E c ∪ Classes.trace E b ∪ (π ∘ a) '' Icc 0 ell ∧
        NeighborhoodSpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
        (∑ x ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl L,
          (B).curves.length x) ≤ 4*(μ).toReal + 2*(Classes.length Γ d + Classes.length Γ e) ∧
        (c = b → ∀ hx : B.surface.project (a (ell/2)) ∈ D.region,
          ∃ γ : E, Subgroup.closure ({(cutLiftGenerator Γ d p : SL(2, ℝ)), (γ : SL(2, ℝ))} :
            Set SL(2, ℝ)) = carrierSubgroup B.surface rfl
              (completeBorderedGeometry_originalMatrixLift E hED) D.region (a (ell/2)) hx) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro hED B L
  classical
  let A := axisLift Γ d p
  let Q := axisLift Γ e q
  let G : SL(2, ℝ) := cutLiftGenerator Γ d p
  let H : SL(2, ℝ) := cutLiftGenerator Γ e q
  have hAS : A ∈ S := ⟨⟨d,hdF,p,rfl⟩,hA⟩
  have hQS : Q ∈ S := ⟨⟨e,heF,q,rfl⟩,hQ⟩
  obtain ⟨hG',c,hc,hGE,hGA,hGl,hcLen,hcTrace,hcInj⟩ :=
    selected_piece_fermi_seam_readout Γ F hs hd z hz d hdF p hA
  obtain ⟨hH,b,hb,hHE,hHQ,hHl,hbLen,hbTrace,hbInj⟩ :=
    selected_piece_fermi_seam_readout Γ F hs hd z hz e heF q hQ
  obtain ⟨c',hc',j,hj⟩ := selected_piece_boundary_lift_is_actual_double_seam Γ F hs hd z hz A hAS
  obtain ⟨b',hb',k,hk⟩ := selected_piece_boundary_lift_is_actual_double_seam Γ F hs hd z hz Q hQS
  have hcc : c' = c := primitive_trace_injective E (by
    rw [hcTrace,hGA]
    change Classes.trace E c' = π '' A
    rw [hj,projection_axisLift])
  have hbb : b' = b := primitive_trace_injective E (by
    rw [hbTrace,hHQ]
    change Classes.trace E b' = π '' Q
    rw [hk,projection_axisLift])
  rw [hcc] at hj
  rw [hbb] at hk
  have hArc := selected_piece_contact_arc_embeds_in_actual_double Γ F hs hd z hz A Q hAS hQS hNe
    a ha ell hEll h₀ h₁ hMin
  have hEnds : π (a 0) ≠ π (a ell) := fun heq => hEll.ne
    (hArc (show 0 ∈ Icc 0 ell from ⟨le_rfl,hEll.le⟩)
      (show ell ∈ Icc 0 ell from ⟨hEll.le,le_rfl⟩) heq)
  have hOpen := (selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz
    A Q hAS hQS hNe a ha ell hEll h₀ h₁ hMin).1
  have hAvoid (t : ℝ) (ht : t ∈ Ioo 0 ell) : π (a t) ∉ Classes.trace E c ∪ Classes.trace E b :=
    fun h => interior_subset_cutOpen Π C hI hC hK hG z hZ hB (hOpen t ht)
      (h.elim (fun h' => ⟨c,hc,h'⟩) (fun h' => ⟨b,hb,h'⟩))
  have hMemG : a 0 ∈ range (hyperbolicAxis G hG') := hGA.symm ▸ h₀
  have hMemH : a ell ∈ range (hyperbolicAxis H hH) := hHQ.symm ▸ h₁
  obtain ⟨u,hu⟩ := hMemG
  obtain ⟨v,hv⟩ := hMemH
  let U (t : ℝ) := hyperbolicAxis G hG' (u+t)
  let r := (axialFermiChart G hG' (a ell)).1/2
  have hU : Isometry U := (isometry_hyperbolicAxis G hG').comp (isometry_add_left u)
  have hRangeU : range (π ∘ U) = Classes.trace E c := by
    rw [range_comp,hcTrace]
    congr 1
    have huOnto : Function.Surjective (fun t : ℝ => u+t) :=
      fun t => ⟨t-u,by ring⟩
    exact Function.Surjective.range_comp huOnto (hyperbolicAxis G hG')
  have hGC (t : ℝ) : hyperbolicAxis G hG' t ∈ A := by
    change hyperbolicAxis G hG' t ∈ axisLift Γ d p
    rw [← hGA]
    exact mem_range_self t
  have hHC (t : ℝ) : hyperbolicAxis H hH t ∈ Q := by
    change hyperbolicAxis H hH t ∈ axisLift Γ e q
    rw [← hHQ]
    exact mem_range_self t
  have hC₀ (t : ℝ) : ell ≤ dist (hyperbolicAxis G hG' t) (a ell) :=
    hMin _ hAS _ hQS hNe _ (hGC t) _ h₁
  have hStartU : hyperbolicAxis G hG' u = a 0 := hu
  have hLeft := advancingWaist_first_contact_endpoint E G hG' a ha u ell hEll hStartU hC₀
  have hPerU : Function.Periodic (π ∘ U) (translationLength G) := by
    have hP := advancingWaist_period E G hG' hGE r u 0
    intro t
    have hh := hP t
    change advancingWaist E G hG' r u (t+translationLength G,0) =
      advancingWaist E G hG' r u (t,0) at hh
    simpa only [advancingWaist_start,Function.comp_apply,U] using hh
  have hMin' (U : Set ℍ) (hU : U ∈ S) (V : Set ℍ) (hV : V ∈ S) (hne : U ≠ V)
      (x : ℍ) (hx : x ∈ U) (y : ℍ) (hy : y ∈ V) : 2*(ell/2) ≤ dist x y := by
    linarith only [hMin U hU V hV hne x hx y hy]
  have hF := pieceDomain_finite_area Γ hFinite F z hz
  have hBoundG := selected_piece_contact_front_length_le_area Γ F hs hd z hz (ell/2)
    (half_pos hEll) hMin' d hdF p hA hF
  have hBoundH := selected_piece_contact_front_length_le_area Γ F hs hd z hz (ell/2)
    (half_pos hEll) hMin' e heF q hQ hF
  have hr : |r| = ell/2 := by
    dsimp [r]
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
      (actual_minimizing_contact_fermi_radial G hG' a ha u ell hEll hu hC₀).1]
  refine ⟨c,hc,b,hb,j,k,hj,hk,?_⟩
  by_cases hcb : c = b
  · have hSame : π '' A = π '' Q := by
      change π '' axisLift Γ d p = π '' axisLift Γ e q
      rw [← hGA,← hHQ,← hcTrace,← hbTrace,hcb]
    obtain ⟨δ,hδ⟩ := selected_piece_same_double_seam_boundary_translate
      Γ F hs hd z hz A Q hAS hQS ell hEll hMin hSame
    let a' (t : ℝ) := (δ : SL(2, ℝ))⁻¹ • a (ell-t)
    let s := (axialFermiChart G hG' (a' ell)).1/2
    have ha' : Isometry a' := reverse_translate_contact_isometry (δ : SL(2, ℝ))⁻¹ a ha ell
    have hAQ : a' 0 ∈ A := by
      have hy : a ell ∈ (fun x : ℍ => δ • x) '' A := hδ ▸ h₁
      obtain ⟨x,hx,hxδ⟩ := hy
      change (δ : SL(2, ℝ))⁻¹ • a (ell-0) ∈ A
      change (δ : SL(2, ℝ)) • x = a ell at hxδ
      rwa [sub_zero,← hxδ,inv_smul_smul]
    have hAQ' : a' 0 ∈ range (hyperbolicAxis G hG') := by
      rw [hGA]
      exact hAQ
    obtain ⟨v',hv'⟩ := hAQ'
    have hC' (w : ℝ) : ell ≤ dist (hyperbolicAxis G hG' w) (a' ell) := by
      have hQ' : δ • hyperbolicAxis G hG' w ∈ Q :=
        hδ.symm ▸ mem_image_of_mem _ (hGC w)
      have hm := hMin _ hAS _ hQS hNe _ h₀ _ hQ'
      have he : dist (hyperbolicAxis G hG' w) (a' ell) =
          dist (a 0) (δ • hyperbolicAxis G hG' w) := by
        calc
          _ = dist ((δ : SL(2, ℝ)) • hyperbolicAxis G hG' w) ((δ : SL(2, ℝ)) • a' ell) :=
            ((isometry_smul ℍ (δ : SL(2, ℝ))).dist_eq _ _).symm
          _ = _ := by simp [a',smul_inv_smul,dist_comm,Subgroup.smul_def]
      exact he.symm ▸ hm
    have hMirror (t : ℝ) : π (a' t) = π (a (ell-t)) :=
      OrbitSurface.projection_smul E (wallEvenSLInclusion Π C z hZ δ⁻¹) (a (ell-t))
    let x := a (ell/2)
    let y := δ⁻¹ • x
    have hx : x ∈ interior C := hOpen _ ⟨half_pos hEll,half_lt_self hEll⟩
    have hy : y ∈ interior C := by
      rw [← preimage_interior Π C hI] at hx ⊢
      change OrbitSurface.projection Π (δ⁻¹ • x) ∈ interior (imageDomain Π C)
      rwa [OrbitSurface.projection_smul]
    let f : ℍ → ℝ := fun w => (axialFermiChart G hG' w).1
    have hNZ (w : ℍ) (hw : w ∈ interior C) : f w ≠ 0 := by
      intro hZero
      have hL : IsClosed A := axisLift_closed Γ d p
      have hI₀ : infDist w A = 0 := by
        change infDist w (axisLift Γ d p) = 0
        rw [← hGA,actual_upstairs_distance_Fermi,show (axialFermiChart G hG' w).1 = 0 from hZero,
          abs_zero]
      exact (hA ((hL.mem_iff_infDist_zero ⟨a 0,h₀⟩).mpr hI₀)).2 hw
    have hConn : IsPreconnected (interior C) := by
      rw [pieceDomain_interior_eq_component Γ F z hz]
      exact isPreconnected_connectedComponentIn
    have hSign := same_strict_sign hConn f (continuous_fst.comp
      (axialFermiChart G hG').continuous).continuousOn hNZ x y hx hy
    have hMidArith : (ell/2)/ell = (1:ℝ)/2 := by field_simp
    have hMem : ell/2 ∈ Icc 0 ell := ⟨(half_pos hEll).le,(half_lt_self hEll).le⟩
    have hRadX := (actual_minimizing_contact_fermi_radial
      G hG' a ha u ell hEll hu hC₀).2 (ell/2) hMem
    have hRadY := (actual_minimizing_contact_fermi_radial
      G hG' a' ha' v' ell hEll hv' hC').2 (ell/2) hMem
    have hX : f x = r := by
      have hh := congrArg Prod.fst hRadX
      rw [hMidArith] at hh
      simpa [f,x,r,div_eq_mul_inv] using hh
    have hY : f y = s := by
      have hh := congrArg Prod.fst hRadY
      rw [hMidArith] at hh
      have hEq : a' (ell/2) = y := by
        change (δ : SL(2, ℝ))⁻¹ • a (ell-ell/2) = (δ : SL(2, ℝ))⁻¹ • a (ell/2)
        rw [show ell-ell/2 = ell/2 by ring]
      rw [hEq] at hh
      simpa [f,s,div_eq_mul_inv] using hh
    have hAbsY : |s| = ell/2 := by
      dsimp [s]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
        (actual_minimizing_contact_fermi_radial G hG' a' ha' v' ell hEll hv' hC').1]
    have hAbsEq : |f x| = |f y| := by rw [hX,hY,hr,hAbsY]
    have hSignsEq : f x = f y := by
      rcases hSign with hp₀ | hn₀
      · rwa [abs_of_pos hp₀.1,abs_of_pos hp₀.2] at hAbsEq
      · rw [abs_of_neg hn₀.1,abs_of_neg hn₀.2] at hAbsEq
        exact neg_injective hAbsEq
    have hRS : r = s := hX.symm.trans (hSignsEq.trans hY)
    have hSide : (axialFermiChart G hG' (a ell)).1 = (axialFermiChart G hG' (a' ell)).1 := by
      dsimp [r,s] at hRS
      linarith only [hRS]
    obtain ⟨t,ht,hRight⟩ := exists_advancingWaist_returning_endpoint E G hG' hGE a a' ha ha'
      u v' ell hEll hu hv' hC' hMirror hEnds hSide
    have hEndU : π (a ell) = π (U t) := by
      have he₀ := hRight 0
      rw [advancingWaist_start,retractingContactBridge_start] at he₀
      exact he₀.symm
    have hAvoidU (t : ℝ) (ht : t ∈ Ioo 0 ell) : π (a t) ∉ range (π ∘ U) := fun h =>
      hAvoid t ht (Or.inl (hRangeU ▸ h))
    obtain ⟨N,D,hN,_,hColl,hVt,hEt,⟨hRecord⟩⟩ :=
      moving_edge_returning_collared_spine_with_parameterized_waist E U a hU ha
        (translationLength G) t ell ht.1 ht.2 hEll hPerU (hcInj u) hArc
        (by simpa [U] using congrArg π hu.symm) hEndU hAvoidU
        univ isOpen_univ (subset_univ _)
    have hBudget := actual_returning_contact_spine_front_budget E hED N D G hG' hGE u t r
      a ha ell hEnds hRecord hLeft hRight
    rw [← Real.cosh_abs r,hr,hGl] at hBudget
    have h := (show 2*Real.cosh (ell/2)*Classes.length Γ d ≤
          2*((μ).toReal + Classes.length Γ d) by
        nlinarith only [hBoundG])
    have hFinal : 2*((μ).toReal + Classes.length Γ d) ≤
        4*(μ).toReal + 2*(Classes.length Γ d + Classes.length Γ e) := by
      linarith only [ENNReal.toReal_nonneg (a := μ),(Classes.length_pos Γ e).le]
    have hUN := hN
    rw [hRangeU] at hUN
    refine ⟨N,D,by simpa only [hcb,union_self] using hUN,hColl,hVt,hEt,
      hBudget.trans (h.trans hFinal),fun _ hxD => ?_⟩
    let γ₀ : E := ⟨G,hGE⟩
    have hStep : γ₀ • U 0 = U (translationLength G) := by
      change G • hyperbolicAxis G hG' (u+0) =
        hyperbolicAxis G hG' (u+translationLength G)
      rw [add_zero,hyperbolicAxis_translates]
    have hStarts : U 0 = a 0 := by simpa [U] using hu
    have hEnds' : π (U 0) ≠ π (U t) := by rwa [hStarts,← hEndU]
    exact actual_returning_contact_carrier_generators_with_waist E hED N D U a hU.continuous
      ha.continuous (translationLength G) t ell hEll γ₀ hStep hStarts hEnds' hRecord hN hxD
  · let a' (t : ℝ) := a (ell-t)
    let V (t : ℝ) := hyperbolicAxis H hH (v+t)
    let s := (axialFermiChart H hH (a' ell)).1/2
    have ha' : Isometry a' := by
      simpa only [one_smul] using reverse_translate_contact_isometry (1 : SL(2,ℝ)) a ha ell
    have hV : Isometry V := (isometry_hyperbolicAxis H hH).comp (isometry_add_left v)
    have hRangeV : range (π ∘ V) = Classes.trace E b := by
      rw [range_comp,hbTrace]
      congr 1
      have hvOnto : Function.Surjective (fun t : ℝ => v+t) :=
        fun t => ⟨t-v,by ring⟩
      exact Function.Surjective.range_comp hvOnto (hyperbolicAxis H hH)
    have hStartV : hyperbolicAxis H hH v = a' 0 := by simpa only [a',sub_zero] using hv
    have hC₁ (t : ℝ) : ell ≤ dist (hyperbolicAxis H hH t) (a' ell) := by
      rw [show a' ell = a 0 by simp [a']]
      rw [dist_comm]
      exact hMin _ hAS _ hQS hNe _ h₀ _ (hHC t)
    have hRight (t : unitInterval) : advancingWaist E H hH s v (0,t) =
        retractingContactBridge E a ha ell (ell,t) := by
      exact (advancingWaist_first_contact_endpoint E H hH a' ha' v ell hEll hStartV hC₁ t).trans
        (retractingContactBridge_reverse_endpoint E a a' ha ha' ell (fun _ => rfl) t)
    have hs' : |s| = ell/2 := by
      dsimp [s]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),
        (actual_minimizing_contact_fermi_radial H hH a' ha' v ell hEll hStartV hC₁).1]
    have hPerV : Function.Periodic (π ∘ V) (translationLength H) := by
      intro t
      have hP := advancingWaist_period E H hH hHE s v 0 t
      change advancingWaist E H hH s v (t+translationLength H,0) =
        advancingWaist E H hH s v (t,0) at hP
      simpa only [advancingWaist_start,Function.comp_apply,V] using hP
    obtain ⟨N,D,hN,_,hColl,_,_,hVt,hEt,⟨hRecord⟩⟩ :=
      moving_edge_connecting_collared_spine_with_parameterized_waists E c b U V a hU hV ha
        (hcLen.symm ▸ hPerU) (hbLen.symm ▸ hPerV)
        (hcLen.symm ▸ hcInj u) (hbLen.symm ▸ hbInj v) hRangeU hRangeV
        (seamClasses_disjoint Π C hI hC hK hG z hZ hB c hc b hb hcb) ell hEll hArc
        (by simpa [U] using congrArg π hu) (by simpa [V] using congrArg π hv) hAvoid
        univ isOpen_univ (subset_univ _)
    have hBudget := actual_connecting_contact_spine_front_budget E hED N D G H hG' hH hGE hHE
      u v r s a ha ell hEnds (hcLen ▸ hbLen ▸ hRecord) hLeft hRight
    have hWidthA := hBoundG
    have hWidthB := hBoundH
    rw [← hGl] at hWidthA
    rw [← hHl] at hWidthB
    rw [← Real.cosh_abs r,hr,← Real.cosh_abs s,hs'] at hBudget
    exact ⟨N,D,hN,hColl,hVt,hEt,hBudget.trans (by nlinarith only [hWidthA,hWidthB,hGl,hHl]),
      fun h => (hcb h).elim⟩

/-- The same original collared frontier's quantitative budget in terms of
the selected area and the two collars that actually touch. -/
theorem selected_piece_contact_spine_advanced_frontier_length
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (d e : Classes.Primitive Γ) (hdF : d ∈ F) (heF : e ∈ F) (p q : Γ)
    (hA : axisLift Γ d p ⊆ frontier C) (hQ : axisLift Γ e q ⊆ frontier C)
    (hNe : axisLift Γ d p ≠ axisLift Γ e q)
    (a : ℝ → ℍ) (ha : Isometry a) (ell : ℝ) (hEll : 0 < ell)
    (h₀ : a 0 ∈ axisLift Γ d p) (h₁ : a ell ∈ axisLift Γ e q)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ell ≤ dist x y) :
    letI : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
    letI : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
    let hED := WP.V5.Stage1.CoreCatalogue.even_finite_area Π C hI hC hK hG z hZ
      (pieceDomain_finite_area Γ hFinite F z hz)
    let B := completeBorderedGeometry E hED
    let L := sourceLoopStraightening B rfl (completeBorderedGeometry_originalMatrixLift E hED)
    ∃ c ∈ T, ∃ b ∈ T, ∃ j k : E,
      axisLift Γ d p = axisLift E c j ∧ axisLift Γ e q = axisLift E b k ∧
      ∃ (N : EmbeddedNetwork.{0, 0} (OrbitSurface E)) (D : NeighborhoodData N),
        N.support = Classes.trace E c ∪ Classes.trace E b ∪ (π ∘ a) '' Icc 0 ell ∧
        NeighborhoodSpineCollars D ∧ N.vertices.card = 2 ∧ Nat.card N.Edge = 3 ∧
        (∑ x ∈ essentialGeodesics B N D WP.Topology.FiniteCyclicInterval.classics rfl L,
          (B).curves.length x) ≤ 4*(μ).toReal + 2*(Classes.length Γ d + Classes.length Γ e) := by
  let : DiscreteTopology E := wallEvenSL_discrete Π C hI hC hK hG z hZ
  let : IsCancelSMul E ℍ := wallEvenSL_free Π C hI hC hK hG z hZ
  intro hED B L
  obtain ⟨c,hc,b,hb,j,k,hj,hk,N,D,hN,hColl,hV,hE,hBudget,_⟩ :=
    selected_piece_contact_spine_advanced_frontier_length_with_returning_waist Γ F hs hd z hz
      hFinite d e hdF heF p q hA hQ hNe a ha ell hEll h₀ h₁ hMin
  exact ⟨c,hc,b,hb,j,k,hj,hk,N,D,hN,hColl,hV,hE,hBudget⟩

end

end WP.Geometry.HyperbolicModel.FiniteCut
