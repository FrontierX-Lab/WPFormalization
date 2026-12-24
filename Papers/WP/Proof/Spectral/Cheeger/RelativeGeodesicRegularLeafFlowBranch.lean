import Mathlib.Topology.Bornology.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Topology.Order.IntermediateValue

/-! The time component of a flow on a connected relative leaf. -/

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Interval

namespace WP.Spectral.RelativeGeodesic

variable {Z : Type*} [TopologicalSpace Z] [AddAction ℝ Z]

/-- The maximal time interval through zero in which the orbit stays on the leaf. -/
def flowTimeComponent (K : Set Z) (x : Z) : Set ℝ :=
  ordConnectedComponent ((fun t : ℝ => t +ᵥ x) ⁻¹' K) 0

instance (K : Set Z) (x : Z) : OrdConnected (flowTimeComponent K x) :=
  inferInstanceAs (OrdConnected (ordConnectedComponent _ _))

omit [TopologicalSpace Z] in
lemma zero_mem_flowTimeComponent {K : Set Z} {x : Z} (hx : x ∈ K) : 0 ∈ flowTimeComponent K x := by
  rw [flowTimeComponent,self_mem_ordConnectedComponent]
  simpa only [mem_preimage,zero_vadd] using hx

omit [TopologicalSpace Z] in
lemma mem_leaf_of_mem_flowTimeComponent {K : Set Z} {x : Z} {t : ℝ}
    (ht : t ∈ flowTimeComponent K x) : t +ᵥ x ∈ K := by
  change t ∈ (fun t : ℝ => t +ᵥ x) ⁻¹' K
  exact ordConnectedComponent_subset ht

/-- The restricted orbit takes values in the original leaf. -/
def flowTimeComponentMap (K : Set Z) (x : Z) : flowTimeComponent K x → K :=
  fun t => ⟨t.val +ᵥ x,mem_leaf_of_mem_flowTimeComponent t.property⟩

lemma continuous_flowTimeComponentMap (K : Set Z) (x : Z)
    (h : Continuous (fun t : ℝ => t +ᵥ x)) : Continuous (flowTimeComponentMap K x) :=
  (h.comp continuous_subtype_val).subtype_mk _

omit [TopologicalSpace Z] in
/-- Starting from a reached point translates its admissible time component
by the actual already elapsed time. -/
lemma add_mem_flowTimeComponent {K : Set Z} {x : Z} {t s : ℝ}
    (ht : t ∈ flowTimeComponent K x) (hs : s ∈ flowTimeComponent K (t +ᵥ x)) :
    t + s ∈ flowTimeComponent K x := by
  refine mem_ordConnectedComponent_trans ht ?_
  rw [mem_ordConnectedComponent]
  intro r hr
  have hr' : r ∈ (fun u => t + u) '' [[(0 : ℝ),s]] := by
    rwa [image_const_add_uIcc,add_zero]
  obtain ⟨u,hu,rfl⟩ := hr'
  have hK : u +ᵥ (t +ᵥ x) ∈ K := hs hu
  simpa only [mem_preimage,add_vadd,add_comm t u] using hK

omit [TopologicalSpace Z] in
lemma neg_mem_flowTimeComponent {K : Set Z} {x : Z} {t : ℝ}
    (ht : t ∈ flowTimeComponent K x) : -t ∈ flowTimeComponent K (t +ᵥ x) := by
  intro r hr
  have hr' : t + r ∈ [[(0 : ℝ),t]] := by
    rw [uIcc_comm]
    have h := (mem_image_of_mem (fun u => t + u) hr)
    rwa [image_const_add_uIcc,add_zero,add_neg_cancel] at h
  have hK : (t + r) +ᵥ x ∈ K := ht hr'
  simpa only [mem_preimage,add_vadd,add_comm t r] using hK

omit [TopologicalSpace Z] in
private theorem flow_branch_range_eq_of_mem {K : Set Z} {x : K} {y : K}
    (h : y ∈ range (flowTimeComponentMap K x.val)) :
    range (flowTimeComponentMap K y.val) = range (flowTimeComponentMap K x.val) := by
  obtain ⟨t,ht⟩ := h
  have hey : t.val +ᵥ x.val = y.val := congrArg Subtype.val ht
  ext z
  constructor
  · rintro ⟨s,hs⟩
    have hs' : s.val ∈ flowTimeComponent K (t.val +ᵥ x.val) := hey.symm ▸ s.property
    refine ⟨⟨t.val + s.val,add_mem_flowTimeComponent t.property hs'⟩,?_⟩
    apply Subtype.ext
    change (t.val + s.val) +ᵥ x.val = z.val
    rw [add_comm,add_vadd,hey]
    exact congrArg Subtype.val hs
  · rintro ⟨s,hs⟩
    have ht' : -t.val ∈ flowTimeComponent K y.val := hey ▸ neg_mem_flowTimeComponent t.property
    have hx : -t.val +ᵥ y.val = x.val := by rw [← hey,neg_vadd_vadd]
    have hs' : s.val ∈ flowTimeComponent K (-t.val +ᵥ y.val) := hx.symm ▸ s.property
    refine ⟨⟨-t.val + s.val,add_mem_flowTimeComponent ht' hs'⟩,?_⟩
    apply Subtype.ext
    change (-t.val + s.val) +ᵥ y.val = z.val
    rw [add_comm,add_vadd,hx]
    exact congrArg Subtype.val hs

/-- Local openness of the original flow on each admissible relative
branch implies that one branch covers the whole connected leaf. -/
theorem flowTimeComponentMap_surjective_of_preconnected (K : Set Z)
    (hK : IsPreconnected K) (hOpen : ∀ x ∈ K, IsOpenMap (flowTimeComponentMap K x))
    (x : Z) (hx : x ∈ K) : Surjective (flowTimeComponentMap K x) := by
  let a : K := ⟨x,hx⟩
  let I := range (flowTimeComponentMap K a.val)
  have hSelf (y : K) : y ∈ range (flowTimeComponentMap K y.val) :=
    ⟨⟨0,zero_mem_flowTimeComponent y.property⟩,Subtype.ext (zero_vadd _ _)⟩
  have hI : IsOpen I := (hOpen a.val a.property).isOpen_range
  have hIc : IsOpen Iᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    refine mem_of_superset ((hOpen y.val y.property).isOpen_range.mem_nhds (hSelf y)) ?_
    intro z hz hzI
    have h1 := flow_branch_range_eq_of_mem hz
    have h2 := flow_branch_range_eq_of_mem hzI
    have he : range (flowTimeComponentMap K y.val) = I := h1.symm.trans h2
    exact hy (he ▸ hSelf y)
  let : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hAll := (show IsClopen I from ⟨isOpen_compl_iff.mp hIc,hI⟩).eq_univ ⟨a,hSelf a⟩
  exact range_eq_univ.mp hAll

/-- An original flow chart at time zero for each point makes the
entire restricted trajectory an open map into its relative leaf. -/
theorem isOpenMap_flowTimeComponentMap_of_near_zero (K : Set Z)
    (hNear : ∀ y : K, ∀ B : Set ℝ, IsOpen B → (0 : ℝ) ∈ B →
      flowTimeComponentMap K y.val '' ((Subtype.val : flowTimeComponent K y.val → ℝ) ⁻¹' B) ∈ 𝓝 y)
    (x : Z) : IsOpenMap (flowTimeComponentMap K x) := by
  intro U hU
  obtain ⟨A,hA,hAU⟩ := isOpen_induced_iff.mp hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨s,hs,rfl⟩
  let y := flowTimeComponentMap K x s
  let B := (fun t : ℝ => s.val + t) ⁻¹' A
  have hB : IsOpen B := hA.preimage (continuous_const.add continuous_id)
  have h0 : (0 : ℝ) ∈ B := by
    change s.val + 0 ∈ A
    rw [add_zero]
    rwa [← hAU] at hs
  refine mem_of_superset (hNear y B hB h0) ?_
  rintro _ ⟨t,ht,rfl⟩
  have hST : s.val + t.val ∈ flowTimeComponent K x := add_mem_flowTimeComponent s.property t.property
  refine ⟨⟨s.val + t.val,hST⟩,?_,?_⟩
  · rw [← hAU]
    exact ht
  · apply Subtype.ext
    change (s.val+t.val) +ᵥ x = t.val +ᵥ (s.val +ᵥ x)
    rw [add_comm,add_vadd]

/-- A reached point is an interior time precisely when its translated
trajectory stays inside the relative leaf for both sufficiently small time directions. -/
theorem mem_interior_flowTimeComponent_iff (K : Set Z) (x : Z) (t : ℝ)
    (ht : t ∈ flowTimeComponent K x) :
    t ∈ interior (flowTimeComponent K x) ↔ ∀ᶠ s in 𝓝 (0 : ℝ), s +ᵥ (t +ᵥ x) ∈ K := by
  constructor
  · intro hi
    have hN := mem_interior_iff_mem_nhds.mp hi
    have hA : ContinuousAt (fun s : ℝ => t + s) 0 := (continuous_const.add continuous_id).continuousAt
    have hT : flowTimeComponent K x ∈ 𝓝 (t + 0) := by simpa using hN
    filter_upwards [hA hT] with s hs
    have h := mem_leaf_of_mem_flowTimeComponent (show t + s ∈ flowTimeComponent K x from hs)
    simpa only [add_comm t s,add_vadd] using h
  · intro hE
    obtain ⟨ε,hε,hεK⟩ := Metric.eventually_nhds_iff_ball.mp hE
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (ball_mem_nhds t hε) ?_
    intro r hr
    let s := r - t
    have hs : s ∈ ball (0 : ℝ) ε := by
      rw [mem_ball,Real.dist_eq,sub_zero]
      simpa [mem_ball,Real.dist_eq,s] using hr
    have hS : s ∈ flowTimeComponent K (t +ᵥ x) := by
      intro u hu
      apply hεK
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt] at hs ⊢
      rcases le_total (0 : ℝ) s with h0 | h0
      · rw [uIcc_of_le h0] at hu
        exact ⟨by linarith [hu.1],hu.2.trans_lt hs.2⟩
      · rw [uIcc_of_ge h0] at hu
        exact ⟨hs.1.trans_le hu.1,by linarith [hu.2]⟩
    have h := add_mem_flowTimeComponent ht hS
    convert h using 1
    dsimp [s]
    ring

/-- The maximal connected time component is closed for a closed leaf. -/
theorem isClosed_flowTimeComponent (K : Set Z) (hK : IsClosed K) (x : Z)
    (hx : x ∈ K) (hF : Continuous (fun t : ℝ => t +ᵥ x)) : IsClosed (flowTimeComponent K x) := by
  let S := (fun t : ℝ => t +ᵥ x) ⁻¹' K
  have hS : IsClosed S := hK.preimage hF
  have h0 : (0 : ℝ) ∈ S := by simpa [S] using hx
  have hEq : flowTimeComponent K x = connectedComponentIn S 0 := by
    apply Subset.antisymm
    · exact (show (flowTimeComponent K x).OrdConnected from inferInstance).isPreconnected.subset_connectedComponentIn
        (zero_mem_flowTimeComponent hx) (fun _ ht => mem_leaf_of_mem_flowTimeComponent ht)
    · let A := connectedComponentIn S 0
      let : OrdConnected A := isPreconnected_connectedComponentIn.ordConnected
      exact subset_ordConnectedComponent (mem_connectedComponentIn h0) (connectedComponentIn_subset S 0)
  rw [hEq,connectedComponentIn_eq_image h0]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

end WP.Spectral.RelativeGeodesic
