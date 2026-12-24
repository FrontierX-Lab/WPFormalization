import Papers.WP.Proof.Geometry.ActualSeparatingCuffTwoArcCrossings
import Papers.WP.Proof.Geometry.ActualOrderedLoopPantsShoreArea
import Papers.WP.Proof.Geometry.CoherentPrimitiveTransport.Periodic

/-! A single actual hit around a primitive period is incompatible with
two different geometric pants vertices on the old cuff. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial MarkedCut
open WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]

/-- A true separating old cuff has either no projected intersection with
the target or at least two. The other original cuffs avoid the target. -/
theorem actual_separating_cuff_target_contact_has_second_point
    (F : Finset (Classes.Primitive Δ))
    (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (hd : ∀ c ∈ F, ∀ k ∈ F, c ≠ k → Disjoint (Classes.trace Δ c) (Classes.trace Δ k))
    (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hDifferent : ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, false)).1 ≠
      ((globalSideEquiv Δ F hs hd).symm (⟨c, hc⟩, true)).1)
    (a : PrimitiveAxis (DeckGroup Δ) univ)
    (ha : InjOn (OrbitSurface.projection Δ ∘ a.axis) (Ico 0 a.period))
    (hAvoid : ∀ k ∈ F, k ≠ c → Disjoint (OrbitSurface.projection Δ '' range a.axis)
      (Classes.trace Δ k))
    (s : ℝ) (hHit : OrbitSurface.projection Δ (a.axis s) ∈ Classes.trace Δ c) :
    ((OrbitSurface.projection Δ '' range a.axis) ∩ Classes.trace Δ c).Nontrivial := by
  by_contra hSingle
  have hSub := Classical.not_not.mp (Set.not_subsingleton_iff.not.mpr hSingle)
  let π := OrbitSurface.projection Δ
  let P := a.period
  let d := (deckEquiv Δ).symm a.deck
  let t := s+P
  let m := (s+t)/2
  have hst : s < t := lt_add_of_pos_right _ a.period_pos
  have hm : m ∈ Ioo s t := ⟨by dsimp only [m]; linarith,by dsimp only [m]; linarith⟩
  have hPrev : m-P < s := by dsimp only [t] at hm; linarith only [hm.2]
  have hStep (x : ℝ) : a.axis (x+P) = d • a.axis x := by
    have h := a.translates x
    rw [show a.deck = deckEquiv Δ d from ((deckEquiv Δ).apply_symm_apply a.deck).symm,
      deckEquiv_apply] at h
    exact h.symm
  have hAway (x : ℝ) (hx : x ∈ Ioo s t) : π (a.axis x) ∉ Classes.trace Δ c := by
    intro hOld
    have he : π (a.axis s) = π (a.axis x) :=
      hSub ⟨mem_image_of_mem _ (mem_range_self _),hHit⟩
        ⟨mem_image_of_mem _ (mem_range_self _),hOld⟩
    obtain ⟨j,hj⟩ := period_congruence_of_injOn (π ∘ a.axis) P a.period_pos
      (rawAxis_projected_periodic Δ a) ha s x he
    have hj₀ : 0 < (j : ℝ) := by
      by_contra! h
      have hNeg : (j : ℝ)*P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h a.period_pos.le
      linarith only [hj,hx.1,hNeg]
    have hj₁ : (j : ℝ) < 1 := by
      by_contra! h
      have hPos : 0 ≤ ((j : ℝ)-1)*P := mul_nonneg (sub_nonneg.mpr h) a.period_pos.le
      dsimp only [t] at hx
      nlinarith only [hPos,hx.2,hj]
    have hj₀' : 0 < j := by exact_mod_cast hj₀
    have hj₁' : j < 1 := by exact_mod_cast hj₁
    omega
  have hInt (x : ℝ) (hx : x ∈ Ioo s t) : π (a.axis x) ∉ cutTrace Δ F := by
    rintro ⟨k,hk,hOld⟩
    by_cases h : k = c
    · exact hAway x hx (h ▸ hOld)
    · exact Set.disjoint_left.mp (hAvoid k hk h)
        (mem_image_of_mem _ (mem_range_self _)) hOld
  obtain ⟨x,hx,he⟩ := hHit
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Δ x (a.axis s)).mp he
  have hs₀ : a.axis s ∈ axisLift Δ c g := ⟨x,hx,hg⟩
  have ht₀ : a.axis t ∈ axisLift Δ c (d*g) := by
    rw [show a.axis t = d • a.axis s from hStep s,← original_cutAxisLift_translate]
    exact mem_image_of_mem _ hs₀
  have hmOff : a.axis m ∉ axisLift Δ c g := fun h =>
    hAway m hm ((projection_axisLift Δ c g).subset (mem_image_of_mem _ h))
  have hSame := actual_separating_cuff_consecutive_interval_same_sign Δ F hs hd c hc
    hDifferent a.axis a.isometry s t hst g (d*g) hs₀ ht₀ hInt
  have hSwitch := original_geodesic_crossing_switches_cutLiftSide Δ c g a.axis a.isometry
    (m-P) s m m hPrev hm.1 hs₀ hmOff
  have htM : a.axis m = d • a.axis (m-P) := by
    have he := hStep (m-P)
    rwa [sub_add_cancel] at he
  have hTransport : cutLiftSide Δ (a.axis m) c (d*g) = cutLiftSide Δ (a.axis (m-P)) c g := by
    rw [htM,original_cutLiftSide_translate]
  have h := hSame.trans (hTransport.trans hSwitch)
  have hImpossible (b : Bool) : b ≠ !b := by cases b <;> decide
  exact hImpossible _ h

namespace MarkedCut

open GlobalFactory

variable {n r : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
    (Ico 0 (Classes.length Δ (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentIndex Δ F hf hS hD

/-- The actual ordered nonloop old edge has distinct original signed
incidence vertices. -/
theorem actual_ordered_nonloop_distinct_signed_sides (i : Fin r)
    (hNonloop : (D).edgeVertex (i, 0) ≠ (D).edgeVertex (i, 1)) :
    ((globalSideEquiv Δ F hS hD).symm ((orderedCutEquiv Δ κ hi) i, false)).1 ≠
      ((globalSideEquiv Δ F hS hD).symm ((orderedCutEquiv Δ κ hi) i, true)).1 := by
  intro he
  apply hNonloop
  apply (α).symm.injective
  rw [actual_ordered_edge_signed_factory_vertex Δ κ hi hs hd hf β i false,
    actual_ordered_edge_signed_factory_vertex Δ κ hi hs hd hf β i true] at he
  exact he

end MarkedCut

end WP.Geometry.HyperbolicModel.FiniteCut
