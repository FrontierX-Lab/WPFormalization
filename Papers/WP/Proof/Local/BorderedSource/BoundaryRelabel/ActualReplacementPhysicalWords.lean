import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualReplacementArcDeckSide
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcPhases

/-! The exact replacement class has the reduced two-sided word used by
the original physical twist at the old cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups Pointwise Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain FreeLoops
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.IntersectionCandidate
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_mem_trace primitive_axis_periodic)

section Native

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

private theorem chamber_image_eq_of_projection_mem_closure
    (F : Finset (Classes.Primitive Δ)) (x y : ℍ) (hx : x ∈ cutOpen Δ F)
    (h : (OrbitSurface.projection Δ) x ∈ closure (ambientComponentImage Δ F y)) :
    ambientComponentImage Δ F x = ambientComponentImage Δ F y := by
  have hV : IsOpen (ambientComponentImage Δ F x) :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.isOpenQuotientMap_projection Δ).isOpenMap _
      (cutComponent_open Δ F x)
  have hxV : (OrbitSurface.projection Δ) x ∈ ambientComponentImage Δ F x := ⟨x,mem_cutComponent Δ F x hx,rfl⟩
  obtain ⟨p,hpV,hpY⟩ := (_root_.mem_closure_iff.mp h) _ hV hxV
  exact ambient_images_eq_of_meet Δ F x y hx ⟨p,hpV,hpY⟩

variable {n r k : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Injective κ)
variable (hs : ∀ i, InjOn ((OrbitSurface.projection Δ) ∘ (Classes.representative Δ (κ i)).axis) (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ κ
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "K" => orderedCut Δ (κ ∘ ι)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (fun i => hs (ι i))
  (fun i j h => hd (ι i) (ι j) (ι.injective.ne h)) hf β
local notation "parent" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "vAt" j:max => (D).edgeVertex j
local notation "W" e:max => componentImage Δ K ((η).symm (parent (vAt (e,0))))
local notation "zSide" j:max => lift Δ F (sideVertex Δ κ hi hs hd j)
local notation "Ω" j:max => ambientComponentImage Δ F (zSide j)
local notation "cuffLoop" e:max => Classes.trace Δ (κ e)

include hs in
/-- The same two intersection points give the physical arc phases and
the reduced replacement factors in the actual old fine chambers. -/
theorem actual_ordered_replacement_phases_in_original_chambers
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (D).edgeVertex (e,(0 : Fin 2)) ≠ (D).edgeVertex (e,(1 : Fin 2)))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (ha : (primitiveLoop Δ a).Simple)
    (hInside : (primitiveLoop Δ a).trace ⊆ W e)
    (hClass : Classes.classOf Δ a ≠ κ e)
    (p q : OrbitSurface Δ) (hNePQ : p ≠ q)
    (hTwo : (primitiveLoop Δ a).trace ∩ cuffLoop e = {p,q}) :
    ∃ (s₀ s₁ t₀ t₁ : ℝ) (b d : Δ) (U V : ℍ),
      let o := Classes.representative Δ (κ e)
      let go := (deckEquiv Δ).symm o.deck
      let gn := b*(deckEquiv Δ).symm a.deck*b⁻¹
      let Y := d⁻¹*go⁻¹
      let Z := go*(gn⁻¹*d)
      s₀ < s₁ ∧ s₁ < s₀+o.period ∧
      (OrbitSurface.projection Δ) (o.axis s₀) = p ∧
      (OrbitSurface.projection Δ) (o.axis s₁) = q ∧
      (b : SL(2, ℝ)) • a.axis t₀ = o.axis s₀ ∧
      (b : SL(2, ℝ)) • a.axis t₁ = (d : SL(2, ℝ)) • o.axis s₁ ∧
      Y*Z = (d⁻¹*b)*((deckEquiv Δ).symm a.deck)⁻¹*(d⁻¹*b)⁻¹ ∧
      U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
      axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
      axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
      cutComponent Δ F U ≠ cutComponent Δ F V ∧
      Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
      Y ∉ Subgroup.zpowers go ∧ Z ∉ Subgroup.zpowers go := by
  classical
  let o := Classes.representative Δ (κ e)
  have ho : (primitiveLoop Δ o).Simple := by
    intro s hs' t ht' he
    have hS : (s : ℝ)*o.period ∈ Ico 0 (Classes.length Δ (κ e)) :=
      ⟨mul_nonneg s.property.1 o.period_pos.le,by
        change (s : ℝ)*o.period < o.period
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show (s:ℝ)<1 from hs'.2) o.period_pos⟩
    have hT : (t : ℝ)*o.period ∈ Ico 0 (Classes.length Δ (κ e)) :=
      ⟨mul_nonneg t.property.1 o.period_pos.le,by
        change (t : ℝ)*o.period < o.period
        simpa only [one_mul] using mul_lt_mul_of_pos_right (show (t:ℝ)<1 from ht'.2) o.period_pos⟩
    exact Subtype.ext (mul_right_cancel₀ o.period_pos.ne' (hs e hS hT he))
  have hOtrace : (primitiveLoop Δ o).trace = cuffLoop e := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨o.axis ((t : ℝ)*o.period),mem_range_self _,rfl⟩
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact primitive_axis_mem_trace Δ o t
  have hDiff : Classes.classOf Δ o ≠ Classes.classOf Δ a := by
    rw [Classes.class_representative]
    exact hClass.symm
  have hp : p ∈ (primitiveLoop Δ o).trace ∩ (primitiveLoop Δ a).trace := by
    rw [hOtrace,inter_comm,hTwo]
    exact Or.inl rfl
  have hq : q ∈ (primitiveLoop Δ o).trace ∩ (primitiveLoop Δ a).trace := by
    rw [hOtrace,inter_comm,hTwo]
    exact Or.inr rfl
  have hCx : CrossAt (cuffLoop e) (primitiveLoop Δ a).trace p := by
    rw [← hOtrace]
    exact primitive_crossAt_of_distinct_class Δ o a ho ha hDiff p hp
  obtain ⟨s₀,s₁,t₀,t₁,b,d,hs01,hsP,ht,htP,hp₀,hq₀,hb,hEnd,
      A,B,C,E,_,_,_,hE,_,_,hY,hZ⟩ :=
    primitive_arc_quartet_original_deck_words Δ o a hDiff p q hNePQ hp hq
  let go := (deckEquiv Δ).symm o.deck
  let gn := b*(deckEquiv Δ).symm a.deck*b⁻¹
  let Y := d⁻¹*go⁻¹
  let Z := go*(gn⁻¹*d)
  let U := (b : SL(2, ℝ)) • a.axis ((t₀+t₁)/2)
  let V := (b : SL(2, ℝ)) • a.axis ((t₀+(t₁-a.period))/2)
  have hBT : (OrbitSurface.projection Δ) (a.axis t₀) = p :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ b _).symm.trans
      ((congrArg (OrbitSurface.projection Δ) hb).trans hp₀)
  have hET : (OrbitSurface.projection Δ) (a.axis t₁) = q :=
    (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ b _).symm.trans
      ((congrArg (OrbitSurface.projection Δ) hEnd).trans ((WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ d _).trans hq₀))
  have hBack : (b : SL(2, ℝ)) • a.axis (t₁-a.period) = (gn⁻¹*d : Δ) • o.axis s₁ := by
    have h := (hE 1).symm.trans E.target
    change (b : SL(2, ℝ)) • a.axis (t₀+1*(t₁-a.period-t₀)) = _ at h
    rwa [show t₀+1*(t₁-a.period-t₀)=t₁-a.period by ring] at h
  have hTWO : (primitiveLoop Δ a).trace ∩ cuffLoop e = {(OrbitSurface.projection Δ) (o.axis s₀),(OrbitSurface.projection Δ) (o.axis s₁)} := by
    rw [hp₀,hq₀]
    exact hTwo
  obtain ⟨hU,hUF,hUG⟩ := actual_ordered_replacement_arc_fine_side_with_frontier Δ κ hi hs hd hf β ι
    e hOmit hNe a ha hInside b d s₀ s₁ t₀ t₁ ht.ne
      (by simpa only [min_eq_left ht.le,max_eq_right ht.le] using htP) hb hEnd hTWO
  have ht' : t₁-a.period < t₀ := by linarith
  obtain ⟨hV,hVF,hVG⟩ := actual_ordered_replacement_arc_fine_side_with_frontier Δ κ hi hs hd hf β ι
    e hOmit hNe a ha hInside b (gn⁻¹*d) s₀ s₁ t₀ (t₁-a.period) ht'.ne'
      (by rw [min_eq_right ht'.le,max_eq_left ht'.le]; linarith) hb hBack hTWO
  have hYpiece : Y ∈ pieceStabilizer Δ F U := by
    have hGo : go ∈ pieceStabilizer Δ F U := by
      have ho' := cutLiftGenerator_mem_pieceStabilizer Δ F (orderedCut_simple Δ κ hs)
        (orderedCut_disjoint Δ κ hd) U hU (κ e) (orderedCutEquiv Δ κ hi e).property 1 hUF
      simpa only [cutLiftGenerator,inv_one,mul_one,one_mul] using ho'
    exact (pieceStabilizer Δ F U).mul_mem ((pieceStabilizer Δ F U).inv_mem hUG)
      ((pieceStabilizer Δ F U).inv_mem hGo)
  have hZpiece : Z ∈ pieceStabilizer Δ F V := by
    have hGo : go ∈ pieceStabilizer Δ F V := by
      have ho' := cutLiftGenerator_mem_pieceStabilizer Δ F (orderedCut_simple Δ κ hs)
        (orderedCut_disjoint Δ κ hd) V hV (κ e) (orderedCutEquiv Δ κ hi e).property 1 hVF
      simpa only [cutLiftGenerator,inv_one,mul_one,one_mul] using ho'
    exact (pieceStabilizer Δ F V).mul_mem hGo hVG
  have hShores := actual_ordered_replacement_axis_opposite_shores Δ κ hi hs hd hf β ι e hOmit hNe
    a ha hInside t₀ t₁ ht htP (by rw [hBT,hET]; exact hTwo) (by rwa [hBT])
  have hUmid : (OrbitSurface.projection Δ) U ∈ ((OrbitSurface.projection Δ) ∘ a.axis) '' Icc t₀ t₁ := by
    refine ⟨(t₀+t₁)/2,⟨by linarith,by linarith⟩,?_⟩
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ b _).symm
  have hVmid : (OrbitSurface.projection Δ) V ∈ ((OrbitSurface.projection Δ) ∘ a.axis) '' Icc t₁ (t₀+a.period) := by
    let t := (t₀+(t₁-a.period))/2
    refine ⟨t+a.period,⟨by dsimp [t]; linarith,by dsimp [t]; linarith⟩,?_⟩
    exact (primitive_axis_periodic Δ a t).trans
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul Δ b _).symm
  have hDifferent : cutComponent Δ F U ≠ cutComponent Δ F V := by
    intro he
    have hImage : ambientComponentImage Δ F U = ambientComponentImage Δ F V :=
      congrArg (fun C : Set ℍ => (OrbitSurface.projection Δ) '' C) he
    have hUV (u v : Fin 2) (hUd : (OrbitSurface.projection Δ) U ∈ closure (Ω (e,u)))
        (hVd : (OrbitSurface.projection Δ) V ∈ closure (Ω (e,v))) : Ω (e,u) = Ω (e,v) :=
      (chamber_image_eq_of_projection_mem_closure Δ F U (zSide (e,u)) hU hUd).symm.trans
        (hImage.trans (chamber_image_eq_of_projection_mem_closure Δ F V (zSide (e,v)) hV hVd))
    have hd' : Disjoint (Ω (e,0)) (Ω (e,1)) :=
      componentImages_disjoint Δ F (fun h => hNe (congrArg (componentEquiv Δ κ hi hs hd hf β) h))
    have hNon : (Ω (e,0)).Nonempty :=
      ⟨(OrbitSurface.projection Δ) (zSide (e,0)),_,mem_cutComponent Δ F _ (lift_mem Δ F _),rfl⟩
    have hEq : Ω (e,0) = Ω (e,1) := by
      rcases hShores with h | h
      · exact hUV 0 1 (h.1 hUmid) (h.2 hVmid)
      · exact (hUV 1 0 (h.1 hUmid) (h.2 hVmid)).symm
    obtain ⟨x,hx⟩ := hNon
    exact Set.disjoint_left.mp hd' hx (hEq ▸ hx)
  have hY' : Y ∉ Subgroup.zpowers go := by
    simpa only [replacement_arc_deck_readout] using hY
  have hZ' : Z ∉ Subgroup.zpowers go := by
    simpa only [replacement_arc_deck_readout,inv_inv] using hZ
  let G := (deckEquiv Δ).symm a.deck
  let C₀ := d⁻¹*b
  have hProd : Y*Z = C₀*G⁻¹*C₀⁻¹ := by dsimp [Y,Z,C₀,G,gn]; group
  exact ⟨s₀,s₁,t₀,t₁,b,d,U,V,hs01,hsP,hp₀,hq₀,hb,hEnd,
    hProd,hU,hV,hUF,hVF,hDifferent,hYpiece,hZpiece,hY',hZ'⟩

include hs in
theorem actual_ordered_replacement_reduced_word_in_original_chambers
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hNe : (D).edgeVertex (e,(0 : Fin 2)) ≠ (D).edgeVertex (e,(1 : Fin 2)))
    (hPants : ∀ a : Fin (D).components, (D).genus a = 0 ∧ (D).boundaryCount a = 3) :
    ∃ (a : PrimitiveAxis (DeckGroup Δ) univ) (Y Z b₀ : Δ) (U V : ℍ),
      (primitiveLoop Δ a).Simple ∧ (primitiveLoop Δ a).trace ⊆ W e ∧
      Classes.classOf Δ a ≠ κ e ∧
      Y*Z = b₀*((deckEquiv Δ).symm a.deck)⁻¹*b₀⁻¹ ∧
      U ∈ cutOpen Δ F ∧ V ∈ cutOpen Δ F ∧
      axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F U) ∧
      axisLift Δ (κ e) 1 ⊆ frontier (pieceDomain Δ F V) ∧
      cutComponent Δ F U ≠ cutComponent Δ F V ∧
      Y ∈ pieceStabilizer Δ F U ∧ Z ∈ pieceStabilizer Δ F V ∧
      Y ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck) ∧
      Z ∉ Subgroup.zpowers ((deckEquiv Δ).symm (Classes.representative Δ (κ e)).deck) := by
  obtain ⟨a,ha,hInside,hClass,p,q,hNePQ,hTwo,_,_⟩ :=
    actual_ordered_cuff_replacement_geodesic_crosses_twice Δ κ hi hs hd hf β ι e hOmit hNe hPants
  obtain ⟨_,_,_,_,b,d,U,V,_,_,_,_,_,_,hProd,hU,hV,hUF,hVF,hDifferent,hY,hZ,hYnc,hZnc⟩ :=
    actual_ordered_replacement_phases_in_original_chambers Δ κ hi hs hd hf β ι
      e hOmit hNe a ha hInside hClass p q hNePQ hTwo
  exact ⟨a,_,_,d⁻¹*b,U,V,ha,hInside,hClass,hProd,hU,hV,hUF,hVF,hDifferent,hY,hZ,hYnc,hZnc⟩

end Native

#print axioms actual_ordered_replacement_phases_in_original_chambers
#print axioms actual_ordered_replacement_reduced_word_in_original_chambers

end WP.V5.BoundaryRelabelProposal
