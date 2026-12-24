import Papers.WP.Proof.Geometry.ActualGeodesicArcSignedShore
import Papers.WP.Proof.Geometry.ActualCyclicCutShoreSigns
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeCoreBoundaryDescent

/-! The two actual consecutive arcs at a cyclic crossing enter the two
signed incident chambers of the chosen original cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial MarkedCut RegionCompletion
open WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport WP.Topology
open WP.V5.Stage1.LeafNeighborhood

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
    (Ico 0 (Classes.length Δ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

local notation "π" => OrbitSurface.projection Δ

/-- A chosen signed incident chamber contains a literal embedded
consecutive arc of any original simple geodesic crossing the cuff twice
or more and avoiding all the other original cuts. -/
theorem exists_actual_crossing_arc_in_signed_incident_chamber
    (c : Classes.Primitive Δ) (hc : c ∈ F) (side : Bool)
    (a : PrimitiveAxis (DeckGroup Δ) univ) (hDifferent : Classes.classOf Δ a ≠ c)
    (ha : InjOn (π ∘ a.axis) (Ico 0 a.period))
    (hAvoid : ∀ k ∈ F, k ≠ c → Disjoint (π '' range a.axis) (Classes.trace Δ k))
    (hTwo : ¬ ((π ∘ a.axis) ⁻¹' Classes.trace Δ c ∩ Ico 0 a.period).Subsingleton) :
    ∃ (u v : ℝ) (g j : Δ), u < v ∧ v < u + a.period ∧
      (∀ t ∈ Ioo u v, π (a.axis t) ∉ cutTrace Δ F) ∧
      InjOn (π ∘ a.axis) (Icc u v) ∧
      a.axis u ∈ axisLift Δ c g ∧ a.axis v ∈ axisLift Δ c j ∧
      ∃ hz : a.axis ((u+v)/2) ∈ cutOpen Δ F,
        factoryVertex Δ F (a.axis ((u+v)/2)) hz =
          ((globalSideEquiv Δ F hs hd).symm (⟨c,hc⟩,side)).1 := by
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
  obtain ⟨n,p,hRange,hGap,_⟩ := finite_periodic_consecutive_intervals B P hBPer
    (actual_primitive_cut_phases_finite Δ c a hDifferent)
    (Set.not_subsingleton_iff.mp hTwo).nonempty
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
  let j (i : Fin (n + 1)) := if i = Fin.last n then d * g (next i) else g (next i)
  have hEnd (i : Fin (n + 1)) : a.axis (v i) ∈ axisLift Δ c (j i) := by
    by_cases hi : i = Fin.last n
    · simp only [v,j,next,periodicSuccessorTime,hi,ite_true]
      rw [hStep,← original_cutAxisLift_translate]
      exact mem_image_of_mem _ (hg _)
    · simpa only [v,j,next,periodicSuccessorTime,hi,ite_false,add_zero] using hg (next i)
  have hInt (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo (p i) (v i)) :
      π (a.axis t) ∉ Classes.trace Δ c := Set.disjoint_left.mp (hGap i).2.2.2.1 ht
  have hOff (i : Fin (n + 1)) : π (a.axis (m i)) ∉ Classes.trace Δ c := hInt i _ (hm i)
  let out (i : Fin (n + 1)) := cutLiftSide Δ (a.axis (m i)) c (g i)
  let inn (i : Fin (n + 1)) := cutLiftSide Δ (a.axis (m i)) c (j i)
  have hOpp (i : Fin (n + 1)) : inn i = !(out (next i)) :=
    actual_cyclic_cut_end_side_is_opposite Δ c a.axis a.isometry P d hStep p g m hg hm hOff i
  have hIntCut (i : Fin (n + 1)) (t : ℝ) (ht : t ∈ Ioo (p i) (v i)) :
      π (a.axis t) ∉ cutTrace Δ F := by
    rintro ⟨k,hk,hP⟩
    by_cases he : k = c
    · exact hInt i t ht (he ▸ hP)
    · exact Set.disjoint_left.mp (hAvoid k hk he) (mem_image_of_mem _ (mem_range_self t)) hP
  have hCuts (i : Fin (n + 1)) : (a.axis (m i)) ∈ cutOpen Δ F ∧
      a.axis (p i) ∈ frontier (pieceDomain Δ F (a.axis (m i))) ∧
      a.axis (v i) ∈ frontier (pieceDomain Δ F (a.axis (m i))) := by
    have hStart : π (a.axis (p i)) ∈ cutTrace Δ F := ⟨c,hc,(hp i).1⟩
    have hFinal : π (a.axis (v i)) ∈ cutTrace Δ F := ⟨c,hc,(hGap i).2.2.1⟩
    obtain ⟨hZ,_,h₀,h₁⟩ :=
      actual_consecutive_geodesic_arc_cut_frontier Δ F a.axis a.isometry
      (p i) (v i) (hGap i).1 (hIntCut i) hStart hFinal
    exact ⟨hZ,h₀,h₁⟩
  have hVertex (i : Fin (n + 1)) (b : Bool) (hb : b = out i ∨ b = inn i) :
      factoryVertex Δ F (a.axis (m i)) (hCuts i).1 =
        ((globalSideEquiv Δ F hs hd).symm (⟨c,hc⟩,b)).1 := by
    rcases hb with rfl | rfl
    · exact (original_signed_vertex_of_frontier_lift Δ F hs hd (a.axis (m i)) (hCuts i).1
        c hc (g i) (cut_lift_whole_frontier Δ F hs hd (a.axis (m i)) (hCuts i).1
          c hc (g i) (a.axis (p i)) (hg i) (hCuts i).2.1)).symm
    · exact (original_signed_vertex_of_frontier_lift Δ F hs hd (a.axis (m i)) (hCuts i).1
        c hc (j i) (cut_lift_whole_frontier Δ F hs hd (a.axis (m i)) (hCuts i).1
          c hc (j i) (a.axis (v i)) (hEnd i) (hCuts i).2.2)).symm
  have hChosen : ∃ i : Fin (n + 1), side = out i ∨ side = inn i := by
    let i : Fin (n + 1) := 0
    by_cases h : side = out (next i)
    · exact ⟨next i,Or.inl h⟩
    have hBool : side = !(out (next i)) := by
      cases hSide : out (next i) <;> cases side <;> simp_all
    exact ⟨i,Or.inr (hBool.trans (hOpp i).symm)⟩
  obtain ⟨i,hi⟩ := hChosen
  have hShort := (hGap i).2.2.2.2 hn
  have hInj : InjOn f (Ico (p i) (p i + P)) := by
    intro x hx y hy he
    obtain ⟨k,hk⟩ := period_congruence_of_injOn f P a.period_pos hPer ha x y he
    have hAbs : |y-x| < P := abs_lt.mpr ⟨by linarith [hx.2,hy.1],by linarith [hy.2,hx.1]⟩
    have hK : |(k : ℝ)| < 1 := by
      have hEq : y-x = (k : ℝ)*P := by linarith only [hk]
      rwa [hEq,abs_mul,abs_of_pos a.period_pos,mul_lt_iff_lt_one_left a.period_pos] at hAbs
    have hk₀ : k = 0 := by
      have h : (-1 : ℤ) < k ∧ k < 1 := by
        exact_mod_cast (abs_lt.mp hK : -(1 : ℝ) < (k : ℝ) ∧ (k : ℝ) < 1)
      omega
    simp only [hk₀,Int.cast_zero,zero_mul,add_zero] at hk
    exact hk.symm
  refine ⟨p i,v i,g i,j i,(hGap i).1,hShort,hIntCut i,hInj.mono ?_,hg i,hEnd i,
    (hCuts i).1,hVertex i side hi⟩
  intro t ht
  exact ⟨ht.1,ht.2.trans_lt hShort⟩

end WP.Geometry.HyperbolicModel.FiniteCut
