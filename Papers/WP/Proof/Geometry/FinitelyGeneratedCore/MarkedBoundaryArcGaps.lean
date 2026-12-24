import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.SubsurfaceBoundaryArcCover
import Papers.WP.Proof.Topology.FiniteGraph.IntervalContactQuotient

/-! A finite set of physical vertices cuts each original arc into closed embedded edges. -/

noncomputable section

open Set Topology

namespace WP.V5.Stage1.FGCore

open WP.V5.Stage1.CoherentLift

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The closed affine parametrization of an actual subinterval of the
original unit interval. -/
private def intervalSubparam (l r : ℝ) (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    C(unitInterval,unitInterval) :=
  ⟨fun t => ⟨l + (r-l)*t.val, by
    have hD : 0 < r-l := sub_pos.mpr hlr
    have hA := mul_nonneg hD.le t.property.1
    have hB := mul_le_mul_of_nonneg_left t.property.2 hD.le
    exact ⟨by linarith,by linarith⟩⟩,
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩

private theorem intervalSubparam_open_range {l r : ℝ} (h0 : 0 ≤ l) (hlr : l < r) (h1 : r ≤ 1) :
    intervalSubparam l r h0 hlr h1 '' Ioo (0 : unitInterval) 1 =
      (Subtype.val : unitInterval → ℝ) ⁻¹' Ioo l r := by
  ext t
  constructor
  · rintro ⟨s,hs,rfl⟩
    change l < l + (r-l)*s.val ∧ l + (r-l)*s.val < r
    have hD := sub_pos.mpr hlr
    exact ⟨by linarith only [mul_pos hD (show (0 : ℝ) < s.val from hs.1)],
      by linarith only [mul_lt_mul_of_pos_left (show s.val < (1 : ℝ) from hs.2) hD]⟩
  · intro ht
    have hD := sub_pos.mpr hlr
    let s := (t.val-l)/(r-l)
    have hS : 0 < s ∧ s < 1 :=
      ⟨div_pos (sub_pos.mpr ht.1) hD,(div_lt_one hD).mpr (sub_lt_sub_right ht.2 l)⟩
    let u : unitInterval := ⟨s,hS.1.le,hS.2.le⟩
    refine ⟨u,hS,Subtype.ext ?_⟩
    change l + (r-l)*s = t.val
    dsimp [s]
    field_simp [hD.ne']; ring

private theorem embedded_real_gap
    (a : C(unitInterval, X)) (ha : Function.Injective a)
    (hOpen : IsOpen (a '' Ioo (0 : unitInterval) 1)) (V : Set X)
    (T : Finset ℝ) (hT : ∀ u : ℝ, u ∈ T ↔ ∃ s : unitInterval, a s ∈ V ∧ s.val = u)
    (g : intervalGap T) :
    ∃ b : C(unitInterval, X), Function.Injective b ∧ b 0 ∈ V ∧ b 1 ∈ V ∧
      IsOpen (b '' Ioo (0 : unitInterval) 1) ∧
      Disjoint (b '' Ioo (0 : unitInterval) 1) V ∧
      b '' Ioo (0 : unitInterval) 1 =
        a '' ((Subtype.val : unitInterval → ℝ) ⁻¹' Ioo (intervalGapLeft g) (intervalGapRight g)) := by
  let l := intervalGapLeft g
  let r := intervalGapRight g
  have hlT : l ∈ T := g.val.1.property
  have hrT : r ∈ T := g.val.2.property
  obtain ⟨ul,hul,hl⟩ := (hT l).mp hlT
  obtain ⟨ur,hur,hr⟩ := (hT r).mp hrT
  have hL : 0 ≤ l := hl ▸ ul.property.1
  have hR : r ≤ 1 := hr ▸ ur.property.2
  have hLR : l < r := g.property.1
  let j := intervalSubparam l r hL hLR hR
  let b := a.comp j
  have hjInj : Function.Injective j := by
    intro s u he
    apply Subtype.ext
    have h := congrArg Subtype.val he
    change l + (r-l)*s.val = l + (r-l)*u.val at h
    exact mul_left_cancel₀ (sub_pos.mpr hLR).ne' (add_left_cancel h)
  have hj0 : j 0 = ul := by
    apply Subtype.ext
    change l + (r-l)*0 = ul.val
    rw [mul_zero,add_zero,hl]
  have hj1 : j 1 = ur := by
    apply Subtype.ext
    change l + (r-l)*1 = ur.val
    rw [mul_one,hr]
    ring
  let G := (Subtype.val : unitInterval → ℝ) ⁻¹' Ioo l r
  have hRange : b '' Ioo (0 : unitInterval) 1 = a '' G := by
    change (a ∘ j) '' Ioo (0 : unitInterval) 1 = a '' G
    have hJ : j '' Ioo (0 : unitInterval) 1 = G := intervalSubparam_open_range hL hLR hR
    calc
      (a ∘ j) '' Ioo (0 : unitInterval) 1 = a '' (j '' Ioo (0 : unitInterval) 1) :=
        (image_image (f := j) (g := a) (Ioo (0 : unitInterval) 1)).symm
      _ = a '' G := congrArg (fun S => a '' S) hJ
  have hGSub : G ⊆ Ioo (0 : unitInterval) 1 :=
    fun _ hu => ⟨hL.trans_lt hu.1,hu.2.trans_le hR⟩
  have hGOpen : IsOpen G := isOpen_Ioo.preimage continuous_subtype_val
  have hEmb := (a.continuous.isClosedEmbedding ha).isInducing
  obtain ⟨W,hW,hEq⟩ := hEmb.isOpen_iff.mp hGOpen
  have hBoth : a '' G = (a '' Ioo (0 : unitInterval) 1) ∩ W := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩
      have hsW : s ∈ a ⁻¹' W := hEq.symm ▸ hs
      exact ⟨⟨s,hGSub hs,rfl⟩,hsW⟩
    · rintro ⟨⟨s,hs,rfl⟩,hsW⟩
      have hsP : s ∈ a ⁻¹' W := hsW
      exact ⟨s,hEq ▸ hsP,rfl⟩
  refine ⟨b,ha.comp hjInj,?_ ,?_ ,?_ ,?_ ,?_⟩
  · change a (j 0) ∈ V
    rwa [hj0]
  · change a (j 1) ∈ V
    rwa [hj1]
  · rw [hRange,hBoth]
    exact hOpen.inter hW
  · rw [hRange]
    apply disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ huV
    exact g.property.2 u.val ((hT u.val).mpr ⟨u,huV,rfl⟩) hu
  · exact hRange

/-- Open intervals between successive marked vertices are actual open
arcs of the frontier. Their closures are embedded intervals with their
two distinct endpoints in the finite marking. -/
theorem real_gap_in_embedded_arc
    (a : C(unitInterval, X)) (ha : Function.Injective a)
    (hOpen : IsOpen (a '' Ioo (0 : unitInterval) 1)) (V : Set X) (hV : V.Finite)
    (h0 : a 0 ∈ V) (h1 : a 1 ∈ V) (t : unitInterval) (ht : a t ∉ V) :
    ∃ b : C(unitInterval, X), Function.Injective b ∧ b 0 ∈ V ∧ b 1 ∈ V ∧
      IsOpen (b '' Ioo (0 : unitInterval) 1) ∧
      Disjoint (b '' Ioo (0 : unitInterval) 1) V ∧ a t ∈ b '' Ioo (0 : unitInterval) 1 := by
  classical
  let S := a ⁻¹' V
  have hS : S.Finite := hV.preimage ha.injOn
  let T := (hS.image (Subtype.val : unitInterval → ℝ)).toFinset
  have hT (u : ℝ) : u ∈ T ↔ ∃ s : unitInterval, a s ∈ V ∧ s.val = u := by
    dsimp only [T]
    rw [Set.Finite.mem_toFinset]
    rfl
  have hT0 : (0 : ℝ) ∈ T := (hT 0).mpr ⟨0,h0,rfl⟩
  have hT1 : (1 : ℝ) ∈ T := (hT 1).mpr ⟨1,h1,rfl⟩
  have htN : t.val ∉ T := by
    intro h
    obtain ⟨s,hs,he⟩ := (hT t.val).mp h
    exact ht ((Subtype.ext he) ▸ hs)
  obtain ⟨g,htg,_⟩ := exists_unique_intervalGap T hT0 hT1 t.property htN
  obtain ⟨b,hI,hB0,hB1,hO,hD,hRange⟩ := embedded_real_gap a ha hOpen V T hT g
  exact ⟨b,hI,hB0,hB1,hO,hD,hRange.symm ▸ ⟨t,htg,rfl⟩⟩

/-- All marked gaps inside an original arc are available in one finite
family. Every unmarked original point is in an open arc of that family. -/
theorem finite_gap_family_in_embedded_arc
    (a : C(unitInterval, X)) (ha : Function.Injective a)
    (hOpen : IsOpen (a '' Ioo (0 : unitInterval) 1)) (V : Set X) (hV : V.Finite)
    (h0 : a 0 ∈ V) (h1 : a 1 ∈ V) :
    ∃ (ι : Type) (_ : Finite ι) (b : ι → C(unitInterval, X)),
      (∀ i, Function.Injective (b i) ∧ b i 0 ∈ V ∧ b i 1 ∈ V ∧
        IsOpen (b i '' Ioo (0 : unitInterval) 1) ∧
        Disjoint (b i '' Ioo (0 : unitInterval) 1) V) ∧
      ∀ t : unitInterval, a t ∉ V → ∃ i, a t ∈ b i '' Ioo (0 : unitInterval) 1 := by
  classical
  let S := a ⁻¹' V
  have hS : S.Finite := hV.preimage ha.injOn
  let T := (hS.image (Subtype.val : unitInterval → ℝ)).toFinset
  have hT (u : ℝ) : u ∈ T ↔ ∃ s : unitInterval, a s ∈ V ∧ s.val = u := by
    dsimp only [T]
    rw [Set.Finite.mem_toFinset]
    rfl
  have hT0 : (0 : ℝ) ∈ T := (hT 0).mpr ⟨0,h0,rfl⟩
  have hT1 : (1 : ℝ) ∈ T := (hT 1).mpr ⟨1,h1,rfl⟩
  choose b hInj hB0 hB1 hOp hD hRange using embedded_real_gap a ha hOpen V T hT
  refine ⟨intervalGap T,inferInstance,b,fun i => ⟨hInj i,hB0 i,hB1 i,hOp i,hD i⟩,?_⟩
  intro t ht
  have htN : t.val ∉ T := by
    intro h
    obtain ⟨s,hs,he⟩ := (hT t.val).mp h
    exact ht ((Subtype.ext he) ▸ hs)
  obtain ⟨g,htg,_⟩ := exists_unique_intervalGap T hT0 hT1 t.property htN
  refine ⟨g,?_⟩
  rw [hRange g]
  exact ⟨t,htg,rfl⟩

/-- An embedded open arc between marked vertices is the whole connected
component of the complement that it meets. -/
theorem embedded_marked_arc_interior_is_component
    (V : Set X) (a : C(unitInterval, X)) (h0 : a 0 ∈ V) (h1 : a 1 ∈ V)
    (hOpen : IsOpen (a '' Ioo (0 : unitInterval) 1))
    (hDis : Disjoint (a '' Ioo (0 : unitInterval) 1) V)
    {q : X} (hq : q ∈ a '' Ioo (0 : unitInterval) 1) :
    connectedComponentIn Vᶜ q = a '' Ioo (0 : unitInterval) 1 := by
  let U := a '' Ioo (0 : unitInterval) 1
  have hUV : U ⊆ Vᶜ := disjoint_left.mp hDis
  have hRange : range a ∩ Vᶜ = U := by
    apply Subset.antisymm
    · rintro _ ⟨⟨t,rfl⟩,ht⟩
      have ht0 : t ≠ 0 := fun he => ht (he.symm ▸ h0)
      have ht1 : t ≠ 1 := fun he => ht (he.symm ▸ h1)
      have hL : (0 : unitInterval) ≤ t := by simp
      have hR : t ≤ (1 : unitInterval) := t.property.2
      exact ⟨t,⟨lt_of_le_of_ne hL ht0.symm,lt_of_le_of_ne hR ht1⟩,rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact ⟨mem_range_self _,hUV ⟨t,ht,rfl⟩⟩
  have hConn : IsPreconnected U := isPreconnected_Ioo.image _ a.continuous.continuousOn
  have hX : IsClosed (range a) := (isCompact_range a.continuous).isClosed
  apply le_antisymm _ (hConn.subset_connectedComponentIn hq hUV)
  have hC := connectedComponentIn_subset Vᶜ q
  have hCov : connectedComponentIn Vᶜ q ⊆ U ∪ (range a)ᶜ := by
    intro y hy
    by_cases hIn : y ∈ range a
    · exact Or.inl (hRange ▸ (show y ∈ range a ∩ Vᶜ from ⟨hIn,hC hy⟩))
    · exact Or.inr hIn
  have hD : Disjoint U (range a)ᶜ := by
    apply disjoint_left.mpr
    intro y hy hNot
    obtain ⟨t,_,ht⟩ := hy
    exact hNot ⟨t,ht⟩
  exact Or.resolve_right
    (isPreconnected_connectedComponentIn.subset_or_subset hOpen hX.isOpen_compl hD hCov)
    (fun hSub => hD.le_bot ⟨hq,hSub (mem_connectedComponentIn (hUV hq))⟩)

end WP.V5.Stage1.FGCore
