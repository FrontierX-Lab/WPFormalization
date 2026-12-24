import Papers.WP.Proof.Geometry.ActualPeriodicAxisNestedShore
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! Two true nested old-cuff shores in one cyclic chamber force two
different original intersections after straightening. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain Axial Axial.PrimitiveRoots
open WP.External.HyperbolicPacking WP.V5.Stage1.PrimitiveTransport

variable (Δ : Subgroup SL(2, ℝ)) [IsCancelSMul Δ ℍ] [DiscreteTopology Δ]

/-- The two old lifts in one true cyclic chamber are both met and their
contacts are inequivalent under any power of the closing deck. -/
theorem actual_two_nested_cut_shores_have_inequivalent_contacts
    (F : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (g u d : Δ) (b : Bool) (q₀ q₁ : ℍ)
    (h₀₁ : originalOpenCutSide Δ c u (!b) ⊆ originalOpenCutSide Δ c g b)
    (h₁₂ : originalOpenCutSide Δ c (d * g) b ⊆ originalOpenCutSide Δ c u (!b))
    (hq₀ : q₀ ∈ originalOpenCutSide Δ c g b) (hq₀' : q₀ ∉ originalOpenCutSide Δ c u (!b))
    (hq₁ : q₁ ∈ originalOpenCutSide Δ c u (!b)) (hq₁' : q₁ ∉ originalOpenCutSide Δ c (d * g) b)
    (S : Set ℍ) (hS : IsConnected S) (hDeck : d ∈ MulAction.stabilizer Δ S) :
    ∃ x ∈ S ∩ axisLift Δ c g, ∃ y ∈ S ∩ axisLift Δ c u, ∀ k : ℤ, d^k • x ≠ y := by
  have hT : originalOpenCutSide Δ c (d * u) (!b) ⊆ originalOpenCutSide Δ c (d * g) b := by
    intro x hx
    let y := d⁻¹ • x
    have he : d • y = x := smul_inv_smul _ _
    have hy := (originalOpenCutSide_smul_iff Δ c d u (!b) y).mp (he.symm ▸ hx)
    exact he ▸ (originalOpenCutSide_smul_iff Δ c d g b y).mpr (h₀₁ hy)
  obtain ⟨x,hx⟩ := actual_invariant_line_meets_nested_cut_wall Δ F c hc g d b q₀
    (h₁₂.trans h₀₁) hq₀ (fun h => hq₀' (h₁₂ h)) S hS hDeck
  obtain ⟨y,hy⟩ := actual_invariant_line_meets_nested_cut_wall Δ F c hc u d (!b) q₁
    (hT.trans h₁₂) hq₁ (fun h => hq₁' (hT h)) S hS hDeck
  refine ⟨x,hx,y,hy,?_⟩
  intro k he
  have hx' : y ∈ axisLift Δ c (d^k * g) := by
    rw [← original_cutAxisLift_translate]
    exact ⟨x,hx.2,he⟩
  have hLine := axisLift_eq_of_meet Δ c hs (d^k * g) u ⟨y,hx',hy.2⟩
  have hAnti := original_open_cut_shores_antitone_deck Δ c g d b (h₁₂.trans h₀₁)
  have hMeet : (originalOpenCutSide Δ c (d^k * g) b ∩ originalOpenCutSide Δ c u (!b)).Nonempty := by
    by_cases hk : k ≤ 0
    · have h := hAnti hk
      change originalOpenCutSide Δ c (d^(0 : ℤ) * g) b ⊆
        originalOpenCutSide Δ c (d^k * g) b at h
      rw [zpow_zero,one_mul] at h
      exact ⟨q₁,h (h₀₁ hq₁),hq₁⟩
    · have hk' : 1 ≤ k := by omega
      have h := hAnti hk'
      change originalOpenCutSide Δ c (d^k * g) b ⊆
        originalOpenCutSide Δ c (d^(1 : ℤ) * g) b at h
      rw [zpow_one] at h
      have hq := (originalOpenCutSide_smul_iff Δ c (d^k) g b q₀).mpr hq₀
      exact ⟨d^k • q₀,hq,h₁₂ (h hq)⟩
  obtain ⟨w,hw₀,hw₁⟩ := hMeet
  have hSign := original_same_line_cut_sign Δ c (d^k * g) u hLine w
  have he' : b = !b := hw₀.2.symm.trans (hSign.trans hw₁.2)
  cases b <;> simp at he'

/-- The old physical trace has at least two different intersections
with the actual simple primitive straightening of a two-shore cycle. -/
theorem actual_simple_primitive_two_nested_shores_cross_twice_or_more
    (F : Finset (Classes.Primitive Δ)) (c : Classes.Primitive Δ) (hc : c ∈ F)
    (hs : InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
      (Ico 0 (Classes.length Δ c)))
    (a : PrimitiveAxis (DeckGroup Δ) univ)
    (ha : InjOn (OrbitSurface.projection Δ ∘ a.axis) (Ico 0 a.period))
    (g u : Δ) (b : Bool) (q₀ q₁ : ℍ)
    (h₀₁ : originalOpenCutSide Δ c u (!b) ⊆ originalOpenCutSide Δ c g b)
    (h₁₂ : originalOpenCutSide Δ c ((deckEquiv Δ).symm a.deck * g) b ⊆ originalOpenCutSide Δ c u (!b))
    (hq₀ : q₀ ∈ originalOpenCutSide Δ c g b) (hq₀' : q₀ ∉ originalOpenCutSide Δ c u (!b))
    (hq₁ : q₁ ∈ originalOpenCutSide Δ c u (!b))
    (hq₁' : q₁ ∉ originalOpenCutSide Δ c ((deckEquiv Δ).symm a.deck * g) b) :
    ((OrbitSurface.projection Δ '' range a.axis) ∩ Classes.trace Δ c).Nontrivial := by
  let d := (deckEquiv Δ).symm a.deck
  have hStep (t : ℝ) : d • a.axis t = a.axis (t + a.period) := by
    have ht := a.translates t
    rw [show a.deck = deckEquiv Δ d from ((deckEquiv Δ).apply_symm_apply a.deck).symm,
      deckEquiv_apply] at ht
    exact ht
  have hDeck : d ∈ MulAction.stabilizer Δ (range a.axis) := by
    apply MulAction.mem_stabilizer_iff.mpr
    change (fun x : ℍ => d • x) '' range a.axis = range a.axis
    ext p
    constructor
    · rintro ⟨_,⟨t,rfl⟩,rfl⟩
      exact ⟨t + a.period,(hStep t).symm⟩
    · rintro ⟨t,rfl⟩
      refine ⟨a.axis (t - a.period),mem_range_self _,?_⟩
      change d • a.axis (t - a.period) = a.axis t
      rw [hStep,sub_add_cancel]
  obtain ⟨x,hx,y,hy,hIneq⟩ :=
    actual_two_nested_cut_shores_have_inequivalent_contacts Δ F c hc hs g u d b q₀ q₁
      h₀₁ h₁₂ hq₀ hq₀' hq₁ hq₁' _ (isConnected_range a.isometry.continuous) hDeck
  let π := OrbitSurface.projection Δ
  refine ⟨π x,⟨mem_image_of_mem _ hx.1,(projection_axisLift Δ c g).subset (mem_image_of_mem _ hx.2)⟩,
    π y,⟨mem_image_of_mem _ hy.1,(projection_axisLift Δ c u).subset (mem_image_of_mem _ hy.2)⟩,?_⟩
  intro he
  obtain ⟨s,hs'⟩ := hx.1
  obtain ⟨t,ht'⟩ := hy.1
  have he' : (π ∘ a.axis) s = (π ∘ a.axis) t := by
    change π (a.axis s) = π (a.axis t)
    rwa [hs',ht']
  obtain ⟨k,hk⟩ := period_congruence_of_injOn (π ∘ a.axis) a.period a.period_pos
    (rawAxis_projected_periodic Δ a) ha s t he'
  apply hIneq k
  rw [← hs',← ht',hk]
  exact zpow_smul_axis (d : SL(2, ℝ)) a.axis a.period hStep k s

end WP.Geometry.HyperbolicModel.FiniteCut
