import Papers.WP.Proof.AlgebraicGeometry.ActualProjClosedComponentAvoidance

/-! Choose actual homogeneous equations that make the original closed
support zero-dimensional while avoiding a smaller bad closed subset. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry TopologicalSpace Topology

namespace WP.AlgebraicGeometry

universe u v

variable {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜]

private def vanish (s : A) : Set (Proj 𝒜) := (Proj.basicOpen 𝒜 s : Set (Proj 𝒜))ᶜ

private theorem cut_dimension_lt {S : Set (Proj 𝒜)} {s : A} {n : ℕ}
    (hDim : topologicalKrullDim S ≤ n)
    (hCut : ∀ Z ∈ irreducibleComponents S,
      ∃ x ∈ Z, (x : Proj 𝒜) ∈ Proj.basicOpen 𝒜 s) :
    topologicalKrullDim (S ∩ vanish 𝒜 s : Set (Proj 𝒜)) < n := by
  let B := {x : S | (x : Proj 𝒜) ∈ vanish 𝒜 s}
  let U := S ∩ vanish 𝒜 s
  let f (x : U) : B := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  let j : B → S := Subtype.val
  let k : S → Proj 𝒜 := Subtype.val
  have hji : IsInducing j := IsInducing.subtypeVal
  have hki : IsInducing k := IsInducing.subtypeVal
  have hComp : IsInducing ((k ∘ j) ∘ f) := IsInducing.subtypeVal
  have hf : IsInducing f := ((hki.comp hji).of_comp_iff (f := f)).mp hComp
  have hClosed : IsClosed B :=
    (Proj.basicOpen 𝒜 s).isOpen.isClosed_compl.preimage continuous_subtype_val
  refine lt_of_le_of_lt hf.topologicalKrullDim_le
    (actualClosedSubspace_dimension_lt_of_noComponent hClosed hDim ?_)
  intro Z hZ hAll
  obtain ⟨x, hx, hOpen⟩ := hCut Z hZ
  exact hAll hx hOpen

private def CanAvoidFinite (allowed : A → Prop) : Prop :=
  ∀ (I : Type v) [Finite I] (p : I → Proj 𝒜), ∃ s, allowed s ∧
    ∀ i, p i ∈ Proj.basicOpen 𝒜 s

private theorem exists_cut_decreases_two [NoetherianSpace (Proj 𝒜)]
    {allowed : A → Prop} (hChoose : CanAvoidFinite 𝒜 allowed)
    {S T : Set (Proj 𝒜)} (hS : IsClosed S) (hT : IsClosed T) {b c : ℕ}
    (hb : topologicalKrullDim S ≤ b) (hc : topologicalKrullDim T ≤ c) :
    ∃ s : A, allowed s ∧
      topologicalKrullDim (S ∩ vanish 𝒜 s : Set (Proj 𝒜)) < b ∧
      topologicalKrullDim (T ∩ vanish 𝒜 s : Set (Proj 𝒜)) < c := by
  let : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  let : QuasiSober T := hT.isClosedEmbedding_subtypeVal.quasiSober
  let : Finite (irreducibleComponents S) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let : Finite (irreducibleComponents T) :=
    Set.finite_coe_iff.mpr NoetherianSpace.finite_irreducibleComponents
  let readS (Z : irreducibleComponents S) : Proj 𝒜 := (genericPoints.ofComponent Z).1.1
  let readT (Z : irreducibleComponents T) : Proj 𝒜 := (genericPoints.ofComponent Z).1.1
  let read := Sum.elim readS readT
  obtain ⟨f, hAllow, hf⟩ := hChoose _ read
  refine ⟨f, hAllow, cut_dimension_lt 𝒜 hb ?_, cut_dimension_lt 𝒜 hc ?_⟩
  · intro Z hZ
    let C : irreducibleComponents S := ⟨Z, hZ⟩
    exact ⟨(genericPoints.ofComponent C).1, (genericPoints.isGenericPoint_ofComponent C).mem,
      hf (.inl C)⟩
  · intro Z hZ
    let C : irreducibleComponents T := ⟨Z, hZ⟩
    exact ⟨(genericPoints.ofComponent C).1, (genericPoints.isGenericPoint_ofComponent C).mem,
      hf (.inr C)⟩

private def residual (S : Set (Proj 𝒜)) (L : List A) : Set (Proj 𝒜) :=
  {x | x ∈ S ∧ ∀ s ∈ L, x ∈ vanish 𝒜 s}

private theorem residual_cons (S : Set (Proj 𝒜)) (s : A) (L : List A) :
    residual 𝒜 S (s :: L) = residual 𝒜 (S ∩ vanish 𝒜 s) L := by
  ext x
  constructor
  · intro h
    exact ⟨⟨h.1, h.2 s (by simp)⟩, fun t ht => h.2 t (List.mem_cons_of_mem _ ht)⟩
  · intro h
    refine ⟨h.1.1, ?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact h.1.2
    · exact h.2 t ht

private theorem residual_univ (L : List A) :
    residual 𝒜 Set.univ L = {x : Proj 𝒜 | ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s} := by
  ext x
  simp [residual, vanish]

private theorem closed_residual_moving [NoetherianSpace (Proj 𝒜)]
    {allowed : A → Prop} (hChoose : CanAvoidFinite 𝒜 allowed)
    {S T : Set (Proj 𝒜)} (hS : IsClosed S) (hT : IsClosed T) {n : ℕ}
    (hDim : topologicalKrullDim S ≤ n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length = n ∧ (∀ s ∈ L, allowed s) ∧
      topologicalKrullDim (residual 𝒜 S L) ≤ 0 ∧ Disjoint (residual 𝒜 S L) T := by
  induction n generalizing S T with
  | zero =>
    have hEmpty : T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let y : T := ⟨x, hx⟩
      let Z : IrreducibleCloseds T :=
        ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
      let p : LTSeries (IrreducibleCloseds T) := RelSeries.singleton _ Z
      exact (Nat.lt_irrefl 0) (Order.krullDim_lt_coe_iff.mp hBad p)
    refine ⟨[], by simp, by simp, ?_, by simp [hEmpty]⟩
    have hEmptyCut : residual 𝒜 S [] = S := by
      ext x
      simp [residual]
    rw [hEmptyCut]
    exact hDim
  | succ n ih =>
    have hBadle : topologicalKrullDim T ≤ n := ENat.WithBot.lt_add_one_iff.mp
      (by simpa only [Nat.cast_succ] using hBad)
    obtain ⟨s, hAllow, hsDrop, htDrop⟩ :=
      exists_cut_decreases_two 𝒜 hChoose hS hT hDim hBadle
    have hVan : IsClosed (vanish 𝒜 s) := (Proj.basicOpen 𝒜 s).isOpen.isClosed_compl
    have hsBound : topologicalKrullDim (S ∩ vanish 𝒜 s : Set (Proj 𝒜)) ≤ n :=
      ENat.WithBot.lt_add_one_iff.mp (by simpa only [Nat.cast_succ] using hsDrop)
    obtain ⟨L, hLen, hHom, hZero, hAvoid⟩ := ih (hS.inter hVan) (hT.inter hVan) hsBound htDrop
    refine ⟨s :: L, by simpa only [List.length_cons] using congrArg Nat.succ hLen,
      ?_, (residual_cons 𝒜 S s L).symm ▸ hZero, ?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact hAllow
      · exact hHom t ht
    · rw [Set.disjoint_left]
      intro x hx ht
      have hv : x ∈ vanish 𝒜 (s : A) := hx.2 s (by simp)
      rw [residual_cons] at hx
      exact Set.disjoint_left.mp hAvoid hx ⟨ht, hv⟩

/-- In an original projective scheme of dimension at most `n`, at most
`n` homogeneous cuts suffice to leave zero-dimensional support disjoint
from a closed subset of dimension strictly below `n`. -/
theorem exists_actualProj_moving_finite_cut_support [Infinite K] [NoetherianSpace (Proj 𝒜)]
    {T : Set (Proj 𝒜)} (hT : IsClosed T) {n : ℕ}
    (hDim : topologicalKrullDim (Proj 𝒜) ≤ n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length ≤ n ∧
      (∀ s ∈ L, ∃ d : ℕ, 0 < d ∧ s ∈ 𝒜 d) ∧
      let S := {x : Proj 𝒜 | ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s}
      topologicalKrullDim S ≤ 0 ∧ Disjoint S T := by
  have hUniv := (topologicalKrullDim_subspace_le (Proj 𝒜) Set.univ).trans hDim
  have hChoose : CanAvoidFinite 𝒜 (fun s => ∃ d : ℕ, 0 < d ∧ s ∈ 𝒜 d) := by
    intro I _ p
    obtain ⟨d, hd, f, hf⟩ := exists_actualProj_positive_homogeneous_avoidance 𝒜 p
    exact ⟨f, ⟨d, hd, f.property⟩, hf⟩
  obtain ⟨L, hLen, hHom, hZero, hAvoid⟩ :=
    closed_residual_moving 𝒜 hChoose isClosed_univ hT hUniv hBad
  rw [residual_univ] at hZero hAvoid
  exact ⟨L, hLen.le, hHom, hZero, hAvoid⟩

/-- A basepoint-free homogeneous degree supplies exactly `n` cuts of
that same degree, with finite-dimensional support in the prescribed
good open. -/
theorem exists_actualProj_moving_cut_support_prescribedDegree
    [Infinite K] [NoetherianSpace (Proj 𝒜)] {d : ℕ}
    (hBasepointFree : ∀ x : Proj 𝒜, ∃ f : 𝒜 d, x ∈ Proj.basicOpen 𝒜 (f : A))
    {T : Set (Proj 𝒜)} (hT : IsClosed T) {n : ℕ}
    (hDim : topologicalKrullDim (Proj 𝒜) ≤ n) (hBad : topologicalKrullDim T < n) :
    ∃ L : List A, L.length = n ∧ (∀ s ∈ L, s ∈ 𝒜 d) ∧
      let S := {x : Proj 𝒜 | ∀ s ∈ L, x ∉ Proj.basicOpen 𝒜 s}
      topologicalKrullDim S ≤ 0 ∧ Disjoint S T := by
  have hChoose : CanAvoidFinite 𝒜 (fun s => s ∈ 𝒜 d) := by
    intro I _ p
    obtain ⟨f, hf⟩ := exists_actualProj_homogeneous_avoidance 𝒜 p d
      (fun i => hBasepointFree (p i))
    exact ⟨f, f.property, hf⟩
  have hUniv := (topologicalKrullDim_subspace_le (Proj 𝒜) Set.univ).trans hDim
  obtain ⟨L, hLen, hHom, hZero, hAvoid⟩ :=
    closed_residual_moving 𝒜 hChoose isClosed_univ hT hUniv hBad
  rw [residual_univ] at hZero hAvoid
  exact ⟨L, hLen, hHom, hZero, hAvoid⟩

end WP.AlgebraicGeometry
