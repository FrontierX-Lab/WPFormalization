import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularLeafFlowBranch
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact

/-! Periodic and interval trajectories of the actual connected regular leaves. -/

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Interval

namespace WP.Spectral.RelativeGeodesic

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] [AddAction ℝ Z]

omit [TopologicalSpace Z] [T2Space Z] in
private theorem orbit_periodic_of_return (x : Z) (τ : ℝ) (hτ : τ +ᵥ x = x) :
    Periodic (fun t : ℝ => t +ᵥ x) τ := by
  intro t
  change (t+τ) +ᵥ x = t +ᵥ x
  rw [add_vadd,hτ]

omit [TopologicalSpace Z] [T2Space Z] in
private theorem orbit_return_of_eq (x : Z) (s t : ℝ) (h : t +ᵥ x = s +ᵥ x) : (t - s) +ᵥ x = x := by
  calc
    (t - s) +ᵥ x = (-s : ℝ) +ᵥ (t +ᵥ x) := by rw [← add_vadd]; congr 1; ring
    _ = x := by rw [h,neg_vadd_vadd]

omit [TopologicalSpace Z] [T2Space Z] in
private theorem eq_univ_flowTimeComponent_of_orbit_period (K : Set Z) (x : Z)
    (s t : ℝ) (hs : s ∈ flowTimeComponent K x) (ht : t ∈ flowTimeComponent K x) (hst : s < t)
    (heq : t +ᵥ x = s +ᵥ x) : flowTimeComponent K x = univ := by
  have hPer := orbit_periodic_of_return x (t-s) (orbit_return_of_eq x s t heq)
  have hK (u : ℝ) : u +ᵥ x ∈ K := by
    obtain ⟨v,hv,he⟩ := hPer.exists_mem_Ico (sub_pos.mpr hst) u s
    rw [he]
    have hv' : v ∈ Icc s t := ⟨hv.1,by linarith [hv.2]⟩
    exact mem_leaf_of_mem_flowTimeComponent (OrdConnected.out (inferInstanceAs (OrdConnected (flowTimeComponent K x))) hs ht hv')
  have hu : ((fun u : ℝ => u +ᵥ x) ⁻¹' K) = univ := eq_univ_of_forall hK
  rw [flowTimeComponent,hu,ordConnectedComponent_univ]

/-- A trajectory that can leave the compact relative leaf is injective
along its maximal connected time interval. -/
theorem injective_restricted_orbit_of_proper_time_component (K : Set Z) (x : Z)
    (hJ : flowTimeComponent K x ≠ univ) : Injective (flowTimeComponentMap K x) := by
  intro s t heq
  have he : s.val +ᵥ x = t.val +ᵥ x := congrArg Subtype.val heq
  apply Subtype.ext
  rcases lt_trichotomy s.val t.val with h | h | h
  · exact (hJ (eq_univ_flowTimeComponent_of_orbit_period K x s.val t.val s.property t.property h he.symm)).elim
  · exact h
  · exact (hJ (eq_univ_flowTimeComponent_of_orbit_period K x t.val s.val t.property s.property h he)).elim

/-- A connected compact leaf that a nonconstant trajectory can leave is
covered injectively by that trajectory on a nondegenerate closed interval. -/
theorem exists_interval_parametrization_of_proper_flow_time_component
    (K : Set Z) (hK : IsCompact K) (hConn : IsPreconnected K)
    (hOpen : ∀ y ∈ K, IsOpenMap (flowTimeComponentMap K y))
    (x : Z) (hx : x ∈ K) (hF : Continuous (fun t : ℝ => t +ᵥ x))
    (hOther : ∃ y ∈ K, y ≠ x) (hJ : flowTimeComponent K x ≠ univ) :
    ∃ a b : ℝ, a < b ∧ flowTimeComponent K x = Icc a b ∧
      InjOn (fun t : ℝ => t +ᵥ x) (Icc a b) ∧ (fun t : ℝ => t +ᵥ x) '' Icc a b = K := by
  let J := flowTimeComponent K x
  let Q := flowTimeComponentMap K x
  have hInj : Injective Q := injective_restricted_orbit_of_proper_time_component K x hJ
  have hSurj : Surjective Q := flowTimeComponentMap_surjective_of_preconnected K hConn hOpen x hx
  let E := (Equiv.ofBijective Q ⟨hInj,hSurj⟩).toHomeomorphOfContinuousOpen
    (continuous_flowTimeComponentMap K x hF) (hOpen x hx)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hCJ : IsCompact J := isCompact_iff_compactSpace.mpr E.symm.compactSpace
  have h0 : 0 ∈ J := zero_mem_flowTimeComponent hx
  have hNon : J.Nonempty := ⟨0,h0⟩
  let a := sInf J
  let b := sSup J
  have ha : a ∈ J := hCJ.sInf_mem hNon
  have hb : b ∈ J := hCJ.sSup_mem hNon
  have hI : J = Icc a b := by
    apply Subset.antisymm
    · intro t ht
      exact ⟨csInf_le hCJ.bddBelow ht,le_csSup hCJ.bddAbove ht⟩
    · exact OrdConnected.out (inferInstanceAs (OrdConnected J)) ha hb
  have hPos : a < b := by
    have hab : a ≤ b := le_csSup hCJ.bddAbove ha
    rcases eq_or_lt_of_le hab with he | hlt
    · obtain ⟨y,hy,hne⟩ := hOther
      obtain ⟨t,ht⟩ := hSurj ⟨y,hy⟩
      have h0a : (0 : ℝ) ∈ Icc a b := by rwa [← hI]
      have hta : t.val ∈ Icc a b := by rw [← hI]; exact t.property
      have ht0 : t.val = 0 := by linarith [h0a.1,h0a.2,hta.1,hta.2]
      have hey : t.val +ᵥ x = y := congrArg Subtype.val ht
      rw [ht0,zero_vadd] at hey
      exact (hne hey.symm).elim
    · exact hlt
  refine ⟨a,b,hPos,hI,?_,?_⟩
  · rw [← hI]
    intro s hs t ht he
    exact congrArg Subtype.val (hInj (show Q ⟨s,hs⟩ = Q ⟨t,ht⟩ from Subtype.ext he))
  · rw [← hI]
    apply Subset.antisymm
    · rintro _ ⟨t,ht,rfl⟩
      exact mem_leaf_of_mem_flowTimeComponent ht
    · intro y hy
      obtain ⟨t,ht⟩ := hSurj ⟨y,hy⟩
      exact ⟨t.val,t.property,congrArg Subtype.val ht⟩

private def orbitalStabilizer (x : Z) : AddSubgroup ℝ where
  carrier := {t | t +ᵥ x = x}
  zero_mem' := zero_vadd ℝ x
  add_mem' {a b} ha hb := by
    change (a + b) +ᵥ x = x
    rw [add_vadd,show b +ᵥ x = x from hb]
    exact ha
  neg_mem' {a} ha := by
    change -a +ᵥ x = x
    calc
      -a +ᵥ x = -a +ᵥ (a +ᵥ x) := congrArg (fun y : Z => -a +ᵥ y) (show a +ᵥ x = x from ha).symm
      _ = x := neg_vadd_vadd _ _

/-- An entire nonconstant open orbit covering a compact leaf has a
least positive return time and is injective over the corresponding period. -/
theorem exists_least_period_of_entire_compact_flow_orbit
    (K : Set Z) (hK : IsCompact K) (hConn : IsPreconnected K)
    (hOpen : ∀ y ∈ K, IsOpenMap (flowTimeComponentMap K y))
    (x : Z) (hx : x ∈ K) (hF : Continuous (fun t : ℝ => t +ᵥ x))
    (hOther : ∃ y ∈ K, y ≠ x) (hJ : flowTimeComponent K x = univ) :
    ∃ τ : ℝ, 0 < τ ∧ Periodic (fun t : ℝ => t +ᵥ x) τ ∧
      InjOn (fun t : ℝ => t +ᵥ x) (Ico 0 τ) ∧ (fun t : ℝ => t +ᵥ x) '' Ico 0 τ = K := by
  let S := orbitalStabilizer x
  let Q := flowTimeComponentMap K x
  have hSurj : Surjective Q := flowTimeComponentMap_surjective_of_preconnected K hConn hOpen x hx
  have hTime (t : ℝ) : t ∈ flowTimeComponent K x := hJ.symm ▸ mem_univ t
  have hBot : S ≠ ⊥ := by
    intro he
    have hInj : Injective Q := by
      intro s t heq
      have hR : t.val - s.val ∈ S := orbit_return_of_eq x s.val t.val (congrArg Subtype.val heq).symm
      rw [he,AddSubgroup.mem_bot,sub_eq_zero] at hR
      exact Subtype.ext hR.symm
    let E := (Equiv.ofBijective Q ⟨hInj,hSurj⟩).toHomeomorphOfContinuousOpen
      (continuous_flowTimeComponentMap K x hF) (hOpen x hx)
    let : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hCJ : IsCompact (flowTimeComponent K x) := isCompact_iff_compactSpace.mpr E.symm.compactSpace
    rw [hJ] at hCJ
    exact not_bddAbove_univ hCJ.bddAbove
  have hCl : IsClosed (S : Set ℝ) := isClosed_eq hF continuous_const
  have hND : ¬ Dense (S : Set ℝ) := by
    intro h
    obtain ⟨y,hy,hyne⟩ := hOther
    obtain ⟨t,ht⟩ := hSurj ⟨y,hy⟩
    have hm : t.val ∈ S := by
      have hd : t.val ∈ closure (S : Set ℝ) := h t.val
      rwa [hCl.closure_eq] at hd
    have he : t.val +ᵥ x = y := congrArg Subtype.val ht
    exact hyne (he.symm.trans hm)
  obtain ⟨τ,hτ⟩ : ∃ τ : ℝ, IsLeast {t | t ∈ S ∧ 0 < t} τ := by
    by_contra h
    exact hND (S.dense_of_no_min hBot h)
  have hPer := orbit_periodic_of_return x τ hτ.1.1
  have hInj : InjOn (fun t : ℝ => t +ᵥ x) (Ico 0 τ) := by
    have hNoLt : ∀ s ∈ Ico 0 τ, ∀ t ∈ Ico 0 τ, s < t → t +ᵥ x ≠ s +ᵥ x := by
      intro s hs t ht hlt he
      have hR : t - s ∈ S := orbit_return_of_eq x s t he
      have hPos : 0 < t - s := sub_pos.mpr hlt
      have hh : τ ≤ t - s := hτ.2 ⟨hR,hPos⟩
      exact (not_le.mpr (by linarith [hs.1,ht.2] : t-s < τ)) hh
    intro s hs t ht he
    rcases lt_trichotomy s t with h | h | h
    · exact (hNoLt s hs t ht h he.symm).elim
    · exact h
    · exact (hNoLt t ht s hs h he).elim
  refine ⟨τ,hτ.1.2,hPer,hInj,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨t,_,rfl⟩
    exact mem_leaf_of_mem_flowTimeComponent (hTime t)
  · intro y hy
    obtain ⟨t,ht⟩ := hSurj ⟨y,hy⟩
    obtain ⟨s,hs,he⟩ := hPer.exists_mem_Ico₀ hτ.1.2 t.val
    exact ⟨s,hs,he.symm.trans (congrArg Subtype.val ht)⟩

end WP.Spectral.RelativeGeodesic
