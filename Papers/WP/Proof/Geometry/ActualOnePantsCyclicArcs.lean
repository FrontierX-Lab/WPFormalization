import Papers.WP.Proof.Geometry.ActualGeodesicArcSignedShore
import Papers.WP.Proof.Geometry.ActualCyclicCutShoreSigns
import Papers.WP.Proof.Geometry.ActualOppositeShoreReturnArcs
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent
import Papers.WP.Proof.Topology.CyclicShoreReturnBalance

/-! Consecutive contacts of a simple primitive across a single actual
nonseparating pants cut land on opposite shores of its sole old cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial MarkedCut RegionCompletion
open WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport
open WP.V5.Stage1.LeafNeighborhood WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
  (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "π" => OrbitSurface.projection Δ

include hs hd hz in
/-- Relocate a genuine same - shore interval to the fixed original pants
piece without changing either its signed shore or its ambient open arc. -/
theorem actual_same_shore_arc_in_original_fixed_piece
    (c : Classes.Primitive Δ) (hc : c ∈ F) (a : ℝ → ℍ) (ha : Isometry a)
    (u v : ℝ) (huv : u < v) (g d : Δ)
    (h₀ : a u ∈ axisLift Δ c g) (h₁ : a v ∈ axisLift Δ c d)
    (hInterior : ∀ t ∈ Ioo u v, π (a t) ∉ cutTrace Δ F)
    (hSimple : InjOn (π ∘ a) (Icc u v))
    (hFixed : ambientComponentImage Δ F (a ((u + v) / 2)) = ambientComponentImage Δ F z)
    (hSame : cutLiftSide Δ (a ((u + v) / 2)) c g = cutLiftSide Δ (a ((u + v) / 2)) c d) :
    ∃ A : ActualSignedCutReturn Δ F z c,
      cutLiftSide Δ z c A.firstLift = cutLiftSide Δ (a ((u + v) / 2)) c g ∧
        (π ∘ A.segment) '' Ioo 0 A.length = (π ∘ a) '' Ioo u v := by
  let w := a ((u + v) / 2)
  have hStart : π (a u) ∈ cutTrace Δ F :=
    ⟨c,hc,(projection_axisLift Δ c g).subset (mem_image_of_mem _ h₀)⟩
  have hEnd : π (a v) ∈ cutTrace Δ F :=
    ⟨c,hc,(projection_axisLift Δ c d).subset (mem_image_of_mem _ h₁)⟩
  obtain ⟨hw,hArc,hFront₀,hFront₁⟩ :=
    actual_consecutive_geodesic_arc_cut_frontier Δ F a ha u v huv hInterior hStart hEnd
  obtain ⟨δ,hδ⟩ := exists_sameImageTransporter Δ F F w z hw hFixed
  have hFrontTransport : (fun x : ℍ => δ • x) '' frontier (pieceDomain Δ F w) =
      frontier (pieceDomain Δ F z) := by
    change (Homeomorph.smul δ) '' frontier (pieceDomain Δ F w) = _
    rw [Homeomorph.image_frontier]
    exact congrArg frontier (translated_domain Δ F F w z δ hδ)
  have hFront (e : Δ) (t : ℝ) (hte : a t ∈ axisLift Δ c e)
      (htF : a t ∈ frontier (pieceDomain Δ F w)) :
      axisLift Δ c (δ * e) ⊆ frontier (pieceDomain Δ F z) := by
    rw [← original_cutAxisLift_translate,← hFrontTransport]
    exact image_mono (cut_lift_whole_frontier Δ F hs hd w hw c hc e (a t) hte htF)
  have hMid : δ • w ∈ cutComponent Δ F z :=
    hδ.subset (mem_image_of_mem _ (mem_cutComponent Δ F w hw))
  have hSide (e : Δ) : cutLiftSide Δ z c (δ * e) = cutLiftSide Δ w c e :=
    (original_cutLiftSide_eq_of_component Δ F z hz c hc _ _ hMid).symm.trans
      (original_cutLiftSide_translate Δ w c δ e)
  let b (t : ℝ) := δ • a (u + t)
  have hb : Isometry b := (OrbitSurface.isometry_action Δ δ).comp (ha.comp (isometry_add_left u))
  have hbπ (t : ℝ) : π (b t) = π (a (u + t)) := OrbitSurface.projection_smul Δ δ _
  have hFirst : b 0 ∈ axisLift Δ c (δ * g) := by
    rw [← original_cutAxisLift_translate]
    simpa only [b,add_zero] using mem_image_of_mem (fun x : ℍ => δ • x) h₀
  have hLast : b (v - u) ∈ axisLift Δ c (δ * d) := by
    rw [← original_cutAxisLift_translate]
    have hbL : b (v - u) = δ • a v := by
      change δ • a (u + (v - u)) = _
      rw [show u + (v - u)=v by ring]
    exact hbL ▸ mem_image_of_mem (fun x : ℍ => δ • x) h₁
  have hSimp : InjOn (π ∘ b) (Icc 0 (v - u)) := by
    intro s hS t hT he
    have hE : π (a (u + s)) = π (a (u + t)) := (hbπ s).symm.trans (he.trans (hbπ t))
    have hUs : u + s ∈ Icc u v := ⟨by linarith only [hS.1],by linarith only [hS.2]⟩
    have hUt : u + t ∈ Icc u v := ⟨by linarith only [hT.1],by linarith only [hT.2]⟩
    exact add_left_cancel (hSimple hUs hUt hE)
  have hOpen (t : ℝ) (ht : t ∈ Ioo 0 (v - u)) : b t ∈ cutComponent Δ F z := by
    have huT : u + t ∈ Ioo u v := ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    exact hδ.subset (mem_image_of_mem _ (hArc (mem_image_of_mem _ huT)))
  let A : ActualSignedCutReturn Δ F z c := ⟨b,hb,v - u,sub_pos.mpr huv,hSimp,δ * g,δ * d,
    hFront g u h₀ hFront₀,hFront d v h₁ hFront₁,hFirst,hLast,hOpen,
    (hSide g).trans (hSame.trans (hSide d).symm)⟩
  refine ⟨A,hSide g,?_⟩
  change (π ∘ b) '' Ioo 0 (v - u) = _
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨u + t,⟨by linarith only [ht.1],by linarith only [ht.2]⟩,(hbπ t).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t - u,⟨by linarith only [ht.1],by linarith only [ht.2]⟩,?_⟩
    change π (b (t - u)) = π (a t)
    rw [hbπ,show u + (t - u)=t by ring]


section Single

variable (c : Classes.Primitive Δ)
local notation "K" => F
local notation "G" => pieceGroup Δ K z
local notation "C" => pieceDomain Δ K z

set_option maxHeartbeats 1300000 in
-- Actual lifts of all intervals are transported to the same original pants piece.
/-- For a one - pants nonseparating cut, any simple original primitive
with several physical intersections has all consecutive arcs between
opposite shores. The endpoint of the final interval uses the actual
closing deck, and the physical arclength order covers all contacts. -/
theorem actual_single_pants_cyclic_arcs_join_opposite_shores
    (hc : c ∈ K)
    (hShores : ∀ b : Bool, ((globalSideEquiv Δ K hs hd).symm (⟨c,hc⟩,b)).1 =
      factoryVertex Δ K z hz)
    (hFin : OrbitSurface.area G (imageDomain G C) ≠ ⊤)
    (hArea : canonicalArea G C univ = ENNReal.ofReal (2 * Real.pi))
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hDifferent : Classes.classOf Δ a ≠ c)
    (ha : InjOn (π ∘ a.axis) (Ico 0 a.period))
    (hAvoid : ∀ k ∈ K, k ≠ c → Disjoint (π '' range a.axis) (Classes.trace Δ k))
    (hTwo : ¬ ((π ∘ a.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 a.period).Subsingleton) :
    let d := (deckEquiv Δ).symm a.deck
    ∃ (n : ℕ) (p : Fin (n + 1) ↪o ℝ) (g : Fin (n + 1) → Δ),
      0 < n ∧ range p = (π ∘ a.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 a.period ∧
      ∀ i, let j := finRotate (n + 1) i
        let v := periodicSuccessorTime a.period p i
        let x := a.axis ((p i + v) / 2)
        let e := if i = Fin.last n then d * g j else g j
        p i < v ∧ v < p i + a.period ∧
        (∀ t ∈ Ioo (p i) v, π (a.axis t) ∉ Classes.trace Δ c) ∧
        a.axis (p i) ∈ axisLift Δ c (g i) ∧ a.axis v ∈ axisLift Δ c e ∧
        cutLiftSide Δ x c (g i) ≠ cutLiftSide Δ x c e := by
  classical
  let P := a.period
  let d := (deckEquiv Δ).symm a.deck
  let f := π ∘ a.axis
  let B := f ⁻¹' Classes.trace Δ c
  have hStep (t : ℝ) : a.axis (t + P) = d • a.axis t := by
    have he := a.translates t
    rw [show a.deck = deckEquiv Δ d from ((deckEquiv Δ).apply_symm_apply a.deck).symm,
      deckEquiv_apply] at he
    exact he.symm
  have hPer := rawAxis_projected_periodic Δ a
  have hBPer (t : ℝ) : t + P ∈ B ↔ t ∈ B := by
    change f (t + P) ∈ Classes.trace Δ c ↔ f t ∈ Classes.trace Δ c
    rw [show f (t + P) = f t from hPer t]
  have hNontrivial := Set.not_subsingleton_iff.mp hTwo
  obtain ⟨n,p,hRange,hGap,hDisj⟩ := finite_periodic_consecutive_intervals B P hBPer
    (actual_primitive_cut_phases_finite Δ c a hDifferent) hNontrivial.nonempty
  have hn : 0 < n := by
    by_contra! h
    have hn₀ : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    apply hTwo
    change (B ∩ Ico 0 P).Subsingleton
    rw [← hRange]
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    apply congrArg p
    apply Fin.ext
    omega
  let v := periodicSuccessorTime P p
  let m (i : Fin (n + 1)) := (p i + v i) / 2
  have hm (i : Fin (n + 1)) : p i < m i ∧ m i < v i :=
    ⟨by dsimp only [m]; linarith only [(hGap i).1],
      by dsimp only [m]; linarith only [(hGap i).1]⟩
  have hp (i : Fin (n + 1)) : p i ∈ B ∩ Ico 0 P := hRange ▸ mem_range_self i
  have hgEx (i : Fin (n + 1)) : ∃ g : Δ, a.axis (p i) ∈ axisLift Δ c g := by
    have hOld : π (a.axis (p i)) ∈ Classes.trace Δ c := (hp i).1
    obtain ⟨x,hx,he⟩ := hOld
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Δ x (a.axis (p i))).mp he
    exact ⟨g,x,hx,hg⟩
  choose g hg using hgEx
  let next := finRotate (n + 1)
  let e (i : Fin (n + 1)) := if i = Fin.last n then d * g (next i) else g (next i)
  have hEnd (i : Fin (n + 1)) : a.axis (v i) ∈ axisLift Δ c (e i) := by
    by_cases hi : i = Fin.last n
    · simp only [v,e,next,periodicSuccessorTime,hi,ite_true]
      rw [hStep,← original_cutAxisLift_translate]
      exact mem_image_of_mem _ (hg _)
    · simpa only [v,e,next,periodicSuccessorTime,hi,ite_false,add_zero] using hg (next i)
  have hInt (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo (p i) (v i)) :
      π (a.axis t) ∉ Classes.trace Δ c := Set.disjoint_left.mp (hGap i).2.2.2.1 ht
  have hOff (i : Fin (n + 1)) : π (a.axis (m i)) ∉ Classes.trace Δ c :=
    hInt i _ (hm i)
  let out (i : Fin (n + 1)) := cutLiftSide Δ (a.axis (m i)) c (g i)
  let inn (i : Fin (n + 1)) := cutLiftSide Δ (a.axis (m i)) c (e i)
  have hOpp (i : Fin (n + 1)) : inn i = !(out (next i)) :=
    actual_cyclic_cut_end_side_is_opposite Δ c a.axis a.isometry P d hStep p g m hg hm hOff i
  have hSimpleShift (u : ℝ) : InjOn f (Ico u (u + P)) := by
    let f' (t : ℝ) := f (u + t)
    have hf' := FreeLoops.injOn_Ico_of_period_congruence f' P a.period_pos fun s t h => by
      obtain ⟨j,hj⟩ := period_congruence_of_injOn f P a.period_pos hPer ha (u + s) (u + t) h
      exact ⟨j,by linarith only [hj]⟩
    intro s hs' t ht' h
    have hs₀ : s - u ∈ Ico 0 P := ⟨by linarith only [hs'.1],by linarith only [hs'.2]⟩
    have ht₀ : t - u ∈ Ico 0 P := ⟨by linarith only [ht'.1],by linarith only [ht'.2]⟩
    have he : f' (s - u) = f' (t - u) := by
      change f (u + (s - u)) = f (u + (t - u))
      rwa [show u + (s - u) = s by ring,show u + (t - u) = t by ring]
    have htEq := hf' hs₀ ht₀ he
    linarith only [htEq]
  have hSimp (i : Fin (n + 1)) : InjOn f (Icc (p i) (v i)) := by
    apply (hSimpleShift (p i)).mono
    intro t ht
    exact ⟨ht.1,ht.2.trans_lt ((hGap i).2.2.2.2 hn)⟩
  have hIntCut (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo (p i) (v i)) :
      π (a.axis t) ∉ cutTrace Δ K := by
    rintro ⟨k,hk,hP⟩
    by_cases he : k = c
    · exact hInt i t ht (he ▸ hP)
    · exact Set.disjoint_left.mp (hAvoid k hk he) (mem_image_of_mem _ (mem_range_self t)) hP
  have hFixed (i : Fin (n + 1)) : ambientComponentImage Δ K (a.axis (m i)) =
      ambientComponentImage Δ K z := by
    have hStart : π (a.axis (p i)) ∈ cutTrace Δ K := ⟨c,hc,(hp i).1⟩
    have hStop : π (a.axis (v i)) ∈ cutTrace Δ K := ⟨c,hc,(hGap i).2.2.1⟩
    obtain ⟨hw,_,hFront,_⟩ := actual_consecutive_geodesic_arc_cut_frontier Δ K a.axis a.isometry
      (p i) (v i) (hGap i).1 (hIntCut i) hStart hStop
    have hWall := cut_lift_whole_frontier Δ K hs hd (a.axis (m i)) hw
      c hc (g i) (a.axis (p i)) (hg i) hFront
    have hInc := original_signed_vertex_of_frontier_lift Δ K hs hd
      (a.axis (m i)) hw c hc (g i) hWall
    have he : factoryVertex Δ K (a.axis (m i)) hw = factoryVertex Δ K z hz :=
      hInc.symm.trans (hShores _)
    rw [factory_image_eq Δ K _ hw, factory_image_eq Δ K z hz, he]
  have hBoth (i : Fin (n + 1)) (hRet : out i = inn i) :
      ∃ A : ActualSignedCutReturn Δ K z c, cutLiftSide Δ z c A.firstLift = out i ∧
        (π ∘ A.segment) '' Ioo 0 A.length = f '' Ioo (p i) (v i) :=
    actual_same_shore_arc_in_original_fixed_piece Δ K hs hd z hz c hc a.axis a.isometry
      (p i) (v i) (hGap i).1 (g i) (e i) (hg i) (hEnd i) (hIntCut i) (hSimp i) (hFixed i) hRet
  have hNo (i : Fin (n + 1)) : out i ≠ inn i := by
    intro hRet
    obtain ⟨j,hRet',hne⟩ := finite_cyclic_signed_shore_returns_balance next out i
      (hRet.trans (hOpp i))
    obtain ⟨A,hA,hArc⟩ := hBoth i hRet
    obtain ⟨D,hD₁,hArc'⟩ := hBoth j (hRet'.trans (hOpp j).symm)
    apply actual_signed_opposite_shore_returns_intersect Δ K hs hd z hz hFin hArea c hc A D
      (by rw [hA,hD₁]; exact Ne.symm hne)
    rw [hArc,hArc']
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨s,hs',rfl⟩ ⟨t,ht',he⟩
    have hIn (i : Fin (n + 1)) {w : ℝ} (hw : w ∈ Ioo (p i) (v i)) : w ∈ Ico (p 0) (p 0 + P) :=
      ⟨(p.monotone (Fin.zero_le i)).trans hw.1.le,hw.2.trans_le (hGap i).2.1⟩
    have he' : s = t := hSimpleShift (p 0) (hIn i hs') (hIn j ht') he.symm
    exact Set.disjoint_left.mp (hDisj (fun hij => hne (congrArg out hij.symm))) hs' (he'.symm ▸ ht')
  exact ⟨n,p,g,hn,hRange,fun i => ⟨(hGap i).1,(hGap i).2.2.2.2 hn,
    hInt i,hg i,hEnd i,hNo i⟩⟩

end Single

end WP.Geometry.HyperbolicModel.FiniteCut
