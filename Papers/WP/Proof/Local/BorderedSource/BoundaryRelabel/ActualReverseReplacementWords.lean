import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementArcDeckSide
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementRefinement

/-! The two old arcs read the reciprocal reduced factors in the actual
chambers of the replacement cut, after their common deck translation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_translate)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "Ω" j:max => ambientComponentImage Δ F (lift Δ F (sideVertex Δ κ hi hs hd j))
local notation "π" => OrbitSurface.projection Δ

include hs in
theorem actual_reversed_replacement_factors_in_original_chambers
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (vAt (e,0)) ≠ (vAt (e,1)))
    (o : PrimitiveAxis (DeckGroup Δ) univ) (ho : (primitiveLoop Δ o).Simple)
    (hInside : (primitiveLoop Δ o).trace ⊆ W e)
    (s₀ s₁ t₀ t₁ : ℝ) (hs01 : s₀ < s₁) (hsP : s₁ < s₀+o.period)
    (b d : Δ)
    (h₀ : (b : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis t₀ = o.axis s₀)
    (h₁ : (b : SL(2, ℝ)) • (Classes.representative Δ (κ e)).axis t₁ =
      (d : SL(2, ℝ)) • o.axis s₁)
    (hTwo : (primitiveLoop Δ o).trace ∩ Classes.trace Δ (κ e) = {π (o.axis s₀),π (o.axis s₁)})
    (hCross : CrossAt (Classes.trace Δ (κ e)) (primitiveLoop Δ o).trace (π (o.axis s₀))) :
    let γ := d⁻¹*b
    let g := (deckEquiv Δ).symm o.deck
    let X := γ⁻¹*d*γ
    let Y := γ⁻¹*(d⁻¹*g⁻¹)*γ
    let U := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+s₀)/2)
    let V := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+(s₀+o.period))/2)
    U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
    axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
    axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
    cutComponent Δ F U ≠ cutComponent Δ F V ∧
    X ∈ pieceStabilizer Δ F U ∧ Y ∈ pieceStabilizer Δ F V := by
  let a := Classes.representative Δ (κ e)
  let γ := d⁻¹*b
  let g := (deckEquiv Δ).symm o.deck
  let X := γ⁻¹*d*γ
  let Y := γ⁻¹*(d⁻¹*g⁻¹)*γ
  let U := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+s₀)/2)
  let V := ((γ⁻¹ : Δ) : SL(2, ℝ)) • o.axis ((s₁+(s₀+o.period))/2)
  have h0 : b • a.axis t₀ = o.axis s₀ := h₀
  have h1 : b • a.axis t₁ = d • o.axis s₁ := h₁
  have hStart : γ⁻¹ • o.axis s₁ = a.axis t₁ := by
    have hG : γ⁻¹*d⁻¹ = b⁻¹ := by dsimp [γ]; group
    rw [← inv_smul_smul d (o.axis s₁),← mul_smul,hG,← h1,inv_smul_smul]
  have hEnd₀ : γ⁻¹ • o.axis s₀ = X • a.axis t₀ := by
    have hG : γ⁻¹*b = X := by dsimp [γ,X]; group
    rw [← h0,← mul_smul,hG]
  have hEnd₁ : γ⁻¹ • o.axis (s₀+o.period) = Y⁻¹ • a.axis t₀ := by
    have hG : γ⁻¹*g*b = Y⁻¹ := by dsimp [γ,Y]; group
    rw [← primitive_axis_translate Δ o s₀]
    change γ⁻¹ • (g • o.axis s₀) = _
    rw [← h0,← mul_smul,← mul_smul,hG]
  have hp₀ : π (a.axis t₀) = π (o.axis s₀) :=
    (OrbitSurface.projection_smul Δ b _).symm.trans (congrArg π h0)
  have hp₁ : π (a.axis t₁) = π (o.axis s₁) :=
    (OrbitSurface.projection_smul Δ b _).symm.trans
      ((congrArg π h1).trans (OrbitSurface.projection_smul Δ d _))
  have hTrace : (primitiveLoop Δ o).trace ∩ Classes.trace Δ (κ e) =
      {π (a.axis t₁),π (a.axis t₀)} := by
    rw [hp₁,hp₀,pair_comm]
    exact hTwo
  obtain ⟨hU,hUF,hX⟩ := actual_ordered_replacement_arc_fine_side_with_frontier Δ κ hi hs hd hf β ι
    e hOmit hNe o ho hInside γ⁻¹ X t₁ t₀ s₁ s₀ hs01.ne'
    (by simpa only [max_eq_left hs01.le,min_eq_right hs01.le] using hsP) hStart hEnd₀ hTrace
  obtain ⟨hV,hVF,hY⟩ := actual_ordered_replacement_arc_fine_side_with_frontier Δ κ hi hs hd hf β ι
    e hOmit hNe o ho hInside γ⁻¹ Y⁻¹ t₁ t₀ s₁ (s₀+o.period) hsP.ne
    (by rw [max_eq_right hsP.le,min_eq_left hsP.le]; linarith) hStart hEnd₁ hTrace
  have hShore := actual_ordered_replacement_axis_opposite_shores Δ κ hi hs hd hf β ι
    e hOmit hNe o ho hInside s₀ s₁ hs01 hsP hTwo hCross
  have hUi : π U ∈ (π ∘ o.axis) '' Icc s₀ s₁ := by
    refine ⟨(s₁+s₀)/2,⟨by linarith,by linarith⟩,?_⟩
    exact (OrbitSurface.projection_smul Δ γ⁻¹ _).symm
  have hVi : π V ∈ (π ∘ o.axis) '' Icc s₁ (s₀+o.period) := by
    refine ⟨(s₁+(s₀+o.period))/2,⟨by linarith,by linarith⟩,?_⟩
    exact (OrbitSurface.projection_smul Δ γ⁻¹ _).symm
  have hRead (u x : ℍ) (hu : u ∈ cutOpen Δ F)
      (hClose : π u ∈ closure (ambientComponentImage Δ F x)) :
      ambientComponentImage Δ F u = ambientComponentImage Δ F x := by
    have hOpen : IsOpen (ambientComponentImage Δ F u) :=
      (OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap _ (cutComponent_open Δ F u)
    have hMem : π u ∈ ambientComponentImage Δ F u := ⟨u,mem_cutComponent Δ F u hu,rfl⟩
    obtain ⟨p,hp,hx⟩ := (_root_.mem_closure_iff.mp hClose) _ hOpen hMem
    exact ambient_images_eq_of_meet Δ F u x hu ⟨p,hp,hx⟩
  have hY' : Y ∈ pieceStabilizer Δ F V := by
    simpa only [inv_inv] using (pieceStabilizer Δ F V).inv_mem hY
  refine ⟨hU,hV,hUF,hVF,?_,hX,hY'⟩
  intro he
  have hUV : ambientComponentImage Δ F U = ambientComponentImage Δ F V :=
    congrArg (fun C : Set ℍ => π '' C) he
  let α := componentEquiv Δ κ hi hs hd hf β
  have hApart : Disjoint (Ω (e,0)) (Ω (e,1)) :=
    componentImages_disjoint Δ F (fun h => hNe (congrArg α h))
  have hEq : Ω (e,0) = Ω (e,1) := by
    rcases hShore with h | h
    · exact (hRead _ _ hU (h.1 hUi)).symm.trans (hUV.trans (hRead _ _ hV (h.2 hVi)))
    · exact ((hRead _ _ hU (h.1 hUi)).symm.trans (hUV.trans (hRead _ _ hV (h.2 hVi)))).symm
  let x := lift Δ F (sideVertex Δ κ hi hs hd (e,0))
  have hx : π x ∈ Ω (e,0) := ⟨x,mem_cutComponent Δ F x (lift_mem Δ F _),rfl⟩
  exact Set.disjoint_left.mp hApart hx (hEq ▸ hx)

#print axioms actual_reversed_replacement_factors_in_original_chambers

end WP.V5.BoundaryRelabelProposal
