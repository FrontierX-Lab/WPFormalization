import Papers.WP.Proof.Geometry.ActualSelectedPieceContactArc
import Papers.WP.Proof.Geometry.ActualSelectedPieceContactBand
import Papers.WP.Proof.Geometry.ActualContactWaistWordLength
import Papers.WP.Proof.Geometry.ActualFiniteCutCanonicalArea

/-! The physical words at an attained contact in the original cut piece.
Their lengths are controlled by actual area and original boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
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
local notation "μ" => OrbitSurface.area Π (imageDomain Π C)

omit [IsCancelSMul ↥Γ ℍ] [DiscreteTopology ↥Γ] in
/-- The true midpoint is on both limiting physical fronts. -/
theorem selected_piece_contact_midpoint_infDist
    (A B : Set ℍ) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ) (h₀ : a 0 ∈ A) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    infDist (a (ℓ/2)) A = ℓ/2 ∧ infDist (a (ℓ/2)) B = ℓ/2 := by
  let x := a (ℓ/2)
  have hL : dist x (a 0) = ℓ/2 := by
    change dist (a (ℓ/2)) (a 0) = _
    rw [ha.dist_eq,Real.dist_eq,sub_zero,abs_of_pos (half_pos hℓ)]
  have hR : dist x (a ℓ) = ℓ/2 := by
    change dist (a (ℓ/2)) (a ℓ) = _
    rw [ha.dist_eq,Real.dist_eq,abs_of_neg (sub_neg.mpr (half_lt_self hℓ))]
    ring
  refine ⟨le_antisymm ((infDist_le_dist_of_mem h₀).trans_eq hL) ?_,
    le_antisymm ((infDist_le_dist_of_mem h₁).trans_eq hR) ?_⟩
  · apply (Metric.le_infDist ⟨a 0,h₀⟩).mpr
    intro y hy
    have h := dist_triangle y x (a ℓ)
    rw [dist_comm y x,hR] at h
    linarith only [h,hMin A hA B hB hAB y hy (a ℓ) h₁]
  · apply (Metric.le_infDist ⟨a ℓ,h₁⟩).mpr
    intro y hy
    have h := dist_triangle (a 0) x y
    rw [dist_comm (a 0) x,hL] at h
    linarith only [h,hMin A hA B hB hAB (a 0) h₀ y hy]

section

include hs hd hz

private theorem selected_boundary_generator_geometry (c : Classes.Primitive Γ) (hc : c ∈ F) (g : Γ)
    (hFront : axisLift Γ c g ⊆ frontier C) :
    let G : SL(2, ℝ) := cutLiftGenerator Γ c g
    ∃ hG : 2 < |Matrix.trace G.val|, range (hyperbolicAxis G hG) = axisLift Γ c g ∧
      translationLength G = Classes.length Γ c := by
  let q : Π := ⟨cutLiftGenerator Γ c g,cutLiftGenerator_mem_pieceGroup Γ F hs hd z hz c hc g hFront⟩
  let u := cutLiftPrimitiveAxis Γ F hs hd z hz c hc g hFront
  have hDeck : u.deck = deckEquiv Π q := rfl
  have hQ := representedAxis_hyperbolic Π u q hDeck
  exact ⟨hQ,(representedAxis_range_eq Π u q hQ hDeck).symm.trans (cutLiftAxis_range Γ c g),
    (representedAxis_period_eq Π u q hDeck).symm⟩

/-- The genuine product of two actual contact periods obeys the two-front
area budget in the same cut component. -/
theorem selected_piece_connecting_contact_word_length_le_area
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (c d : Classes.Primitive Γ) (hc : c ∈ F) (hdF : d ∈ F) (g h : Γ)
    (hC : axisLift Γ c g ⊆ frontier C) (hD : axisLift Γ d h ⊆ frontier C)
    (hNe : axisLift Γ c g ≠ axisLift Γ d h)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ axisLift Γ c g) (h₁ : a ℓ ∈ axisLift Γ d h)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    translationLength ((cutLiftGenerator Γ c g : SL(2, ℝ)) * cutLiftGenerator Γ d h) ≤
      2 * (μ).toReal + (Classes.length Γ c + Classes.length Γ d) := by
  obtain ⟨hG,hGA,hGl⟩ := selected_boundary_generator_geometry Γ F hs hd z hz c hc g hC
  obtain ⟨hH,hHB,hHl⟩ := selected_boundary_generator_geometry Γ F hs hd z hz d hdF h hD
  obtain ⟨hxA,hxB⟩ := selected_piece_contact_midpoint_infDist Γ F z _ _
    ⟨⟨c,hc,g,rfl⟩,hC⟩ ⟨⟨d,hdF,h,rfl⟩,hD⟩ hNe a ha ℓ hℓ h₀ h₁ hMin
  have hM (U : Set ℍ) (hU : U ∈ S) (V : Set ℍ) (hV : V ∈ S) (hne : U ≠ V)
      (x : ℍ) (hx : x ∈ U) (y : ℍ) (hy : y ∈ V) : 2 * (ℓ/2) ≤ dist x y := by
    linarith only [hMin U hU V hV hne x hx y hy]
  have hF := pieceDomain_finite_area Γ hFinite F z hz
  have hcBound := selected_piece_contact_front_length_le_area Γ F hs hd z hz (ℓ/2)
    (half_pos hℓ) hM c hc g hC hF
  have hdBound := selected_piece_contact_front_length_le_area Γ F hs hd z hz (ℓ/2)
    (half_pos hℓ) hM d hdF h hD hF
  have hWord := actual_waist_period_product_length_le_front_lengths _ _ hG hH (a (ℓ/2)) (ℓ/2)
    (hGA ▸ hxA.le) (hHB ▸ hxB.le)
  rw [hGl,hHl,add_mul] at hWord
  linarith only [hcBound,hdBound,hWord]

set_option maxHeartbeats 800000 in
-- The actual deck translate preserves the chosen cut component, fixing the signed front.
/-- Adjacent returning words in a selected piece have total length at most
one actual front, bounded by the area and its original old cuff. -/
theorem selected_piece_returning_contact_words_length_le_area
    (hFinite : OrbitSurface.area Γ univ ≠ ⊤)
    (c : Classes.Primitive Γ) (hc : c ∈ F) (g : Γ) (hC : axisLift Γ c g ⊆ frontier C)
    (δ : Π) (B : Set ℍ) (hB : B = (fun x : ℍ => δ • x) '' axisLift Γ c g)
    (hNe : axisLift Γ c g ≠ B)
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (h₀ : a 0 ∈ axisLift Γ c g) (h₁ : a ℓ ∈ B)
    (hMin : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, ℓ ≤ dist x y) :
    let G : SL(2, ℝ) := cutLiftGenerator Γ c g
    ∃ n : ℤ, translationLength (G ^ n * (δ : SL(2, ℝ))⁻¹) +
      translationLength (G ^ (n+1) * (δ : SL(2, ℝ))⁻¹) ≤ (μ).toReal + Classes.length Γ c := by
  let L := axisLift Γ c g
  let G : SL(2, ℝ) := cutLiftGenerator Γ c g
  let x := a (ℓ/2)
  let y := δ⁻¹ • x
  have hL : L ∈ S := ⟨⟨c,hc,g,rfl⟩,hC⟩
  have hB' : B ∈ S := hB ▸ pieceBoundaryLiftLines_translate Γ F z δ hL
  obtain ⟨hG,hGA,hGl⟩ := selected_boundary_generator_geometry Γ F hs hd z hz c hc g hC
  obtain ⟨hxA,hxB⟩ := selected_piece_contact_midpoint_infDist Γ F z _ _ hL hB' hNe
    a ha ℓ hℓ h₀ h₁ hMin
  have hOpen := (selected_piece_contact_arc_intrinsic_projection_injective Γ F hs hd z hz
    _ _ hL hB' hNe a ha ℓ hℓ h₀ h₁ hMin).1
  have hxC : x ∈ interior C := hOpen _ ⟨half_pos hℓ,half_lt_self hℓ⟩
  have hyC : y ∈ interior C := by
    rw [← preimage_interior Π C (pieceDomain_invariant Γ F z)] at hxC ⊢
    change OrbitSurface.projection Π (δ⁻¹ • x) ∈ interior (imageDomain Π C)
    rwa [OrbitSurface.projection_smul]
  have hyA : infDist y L = ℓ/2 := by
    have he := infDist_image (isometry_smul ℍ (δ : SL(2, ℝ))) (x := y) (t := L)
    change infDist (δ • (δ⁻¹ • x)) ((fun x : ℍ => δ • x) '' L) = infDist y L at he
    rw [smul_inv_smul,← hB,hxB] at he
    exact he.symm
  let f := fun w : ℍ => (axialFermiChart G hG w).1
  have hf (w : ℍ) : infDist w L = |f w| := by
    change infDist w (axisLift Γ c g) = _
    rw [← hGA,actual_upstairs_distance_Fermi]
  have hAbs : |f x| = |f y| := by rw [← hf,← hf,hxA,hyA]
  have hNZ (w : ℍ) (hw : w ∈ interior C) : f w ≠ 0 := by
    intro he
    have hclosed : IsClosed L := axisLift_closed Γ c g
    have hwL := (hclosed.mem_iff_infDist_zero (show L.Nonempty from ⟨a 0,h₀⟩)).mpr
      (by rw [hf,he,abs_zero])
    exact (hC hwL).2 hw
  have hConn : IsPreconnected (interior C) := by
    rw [pieceDomain_interior_eq_component Γ F z hz]
    exact isPreconnected_connectedComponentIn
  have hsides := same_strict_sign hConn f (continuous_fst.comp
    (axialFermiChart G hG).continuous).continuousOn hNZ x y hxC hyC
  have hfEq : f x = f y := by
    rcases hsides with hp | hn
    · rwa [abs_of_pos hp.1,abs_of_pos hp.2] at hAbs
    · rw [abs_of_neg hn.1,abs_of_neg hn.2] at hAbs
      exact neg_injective hAbs
  have hRad : (coordinates G hG x).1 = (coordinates G hG ((δ : SL(2, ℝ))⁻¹ • x)).1 := by
    have e (w : ℍ) : f w = Real.arsinh (coordinates G hG w).1 := by
      dsimp only [f]
      rw [axialFermiChart_formula]
    rw [e,e] at hfEq
    exact Real.arsinh_injective hfEq
  obtain ⟨n,hn⟩ := exists_actual_returning_contact_words_le_front G δ hG x hRad
  rw [hGl,hGA,hxA] at hn
  have hM (U : Set ℍ) (hU : U ∈ S) (V : Set ℍ) (hV : V ∈ S) (hne : U ≠ V)
      (x : ℍ) (hx : x ∈ U) (y : ℍ) (hy : y ∈ V) : 2 * (ℓ/2) ≤ dist x y := by
    linarith only [hMin U hU V hV hne x hx y hy]
  exact ⟨n,hn.trans (selected_piece_contact_front_length_le_area Γ F hs hd z hz (ℓ/2)
    (half_pos hℓ) hM c hc g hC (pieceDomain_finite_area Γ hFinite F z hz))⟩

end

end WP.Geometry.HyperbolicModel.FiniteCut
