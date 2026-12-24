import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Bases

/-! Compact-transporter finiteness supplies finite isotropy neighborhoods
in the original first-countable marked topology. -/

set_option autoImplicit false

open Set Filter Topology

namespace WP.V5.Local.BorderedSource

variable {K X : Type*} [Group K] [TopologicalSpace X] [T2Space X]
  [FirstCountableTopology X] [MulAction K X] [ContinuousConstSMul K X]
  [ProperlyDiscontinuousSMul K X]

/-- Two points admit neighborhoods whose intersecting translates come
from elements carrying the first center to the second center. -/
theorem firstCountable_proper_action_separates_transporters (x y : X) :
    ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y,
      ∀ a : K, a • x ≠ y → Disjoint ((a • ·) '' U) V := by
  classical
  by_contra hNo
  obtain ⟨U,hU⟩ := (𝓝 x).exists_antitone_basis
  obtain ⟨V,hV⟩ := (𝓝 y).exists_antitone_basis
  have hBad (n : ℕ) : ∃ (a : K) (u : X), a • x ≠ y ∧ u ∈ U n ∧ a • u ∈ V n := by
    by_contra! hn
    apply hNo
    refine ⟨U n,hU.toHasBasis.mem_of_mem trivial,V n,hV.toHasBasis.mem_of_mem trivial,?_⟩
    intro a ha
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ hv
    exact hn a u ha hu hv
  choose a u ha hu hv using hBad
  let v (n : ℕ) := a n • u n
  have hUlim : Tendsto u atTop (𝓝 x) := hU.toHasBasis.tendsto_right_iff.mpr fun m _ =>
    (eventually_ge_atTop m).mono fun n hn => hU.antitone hn (hu n)
  have hVlim : Tendsto v atTop (𝓝 y) := hV.toHasBasis.tendsto_right_iff.mpr fun m _ =>
    (eventually_ge_atTop m).mono fun n hn => hV.antitone hn (hv n)
  let W : Set K := {b | ((b • ·) '' insert x (range u) ∩ insert y (range v)).Nonempty}
  have hFin : W.Finite := finite_disjoint_inter_image hUlim.isCompact_insert_range
    hVlim.isCompact_insert_range
  have hMem : ∀ n, a n ∈ W := fun n =>
    ⟨v n,⟨⟨u n,mem_insert_of_mem _ (mem_range_self n),rfl⟩,
      mem_insert_of_mem _ (mem_range_self n)⟩⟩
  have hFreq : ∃ᶠ n in atTop, ∃ b ∈ W, a n = b :=
    (Eventually.of_forall (fun n => ⟨a n,hMem n,rfl⟩)).frequently
  obtain ⟨b,_,hb⟩ := hFin.frequently_exists.mp hFreq
  have hB : Tendsto (fun n => b • u n) atTop (𝓝 (b • x)) :=
    (continuous_const_smul b).continuousAt.tendsto.comp hUlim
  have hEq : b • x = y := tendsto_nhds_unique_of_frequently_eq hB hVlim (hb.mono fun n hn => by
    change b • u n = a n • u n
    rw [hn])
  obtain ⟨n,hn⟩ := hb.exists
  exact ha n (hn.symm ▸ hEq)

/-- Each actual marked point has an open finite-stabilizer neighborhood
with disjoint translates from group elements outside its stabilizer. -/
theorem firstCountable_proper_action_invariant_chart (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      (∀ a : MulAction.stabilizer K x, (a.val • ·) '' U = U) ∧
      ∀ a : K, a • x ≠ x → Disjoint ((a • ·) '' U) U := by
  obtain ⟨A,hA,B,hB,hSep⟩ := firstCountable_proper_action_separates_transporters (K := K) x x
  let H := MulAction.stabilizer K x
  let : Finite H := (ProperlyDiscontinuousSMul.finite_stabilizer x).to_subtype
  let C := interior (A ∩ B)
  let U := ⋂ a : H, (a.val • ·) '' C
  have hOpen : IsOpen U := isOpen_iInter_of_finite fun a : H =>
    isOpenMap_smul a.val _ isOpen_interior
  have hX : x ∈ C := mem_interior_iff_mem_nhds.mpr (inter_mem hA hB)
  have hx : x ∈ U := mem_iInter.mpr fun a : H => ⟨x,hX,a.property⟩
  have hSub : U ⊆ A ∩ B := by
    intro y hy
    obtain ⟨z,hz,he⟩ := mem_iInter.mp hy (1 : H)
    change ((1 : H) : K) • z = y at he
    simp only [Subgroup.coe_one,one_smul] at he
    exact he ▸ interior_subset hz
  have hMove (a : H) : (a.val • ·) '' U ⊆ U := by
    rintro _ ⟨y,hy,rfl⟩
    refine mem_iInter.mpr fun b : H => ?_
    obtain ⟨z,hz,he⟩ := mem_iInter.mp hy (a⁻¹ * b)
    refine ⟨z,hz,?_⟩
    change (b : K) • z = (a : K) • y
    change ((a⁻¹ * b : H) : K) • z = y at he
    rw [← he,← mul_smul,Subgroup.coe_mul,Subgroup.coe_inv,mul_inv_cancel_left]
  refine ⟨U,hOpen,hx,fun a => subset_antisymm (hMove a) ?_,fun a ha => ?_⟩
  · intro y hy
    exact ⟨a.val⁻¹ • y,hMove a⁻¹ ⟨y,hy,rfl⟩,smul_inv_smul _ _⟩
  · exact (hSep a ha).mono (image_mono (hSub.trans inter_subset_left))
      (hSub.trans inter_subset_right)

end WP.V5.Local.BorderedSource
