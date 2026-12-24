import Papers.WP.Proof.Spectral.Huang.RecordSource.SeparatingOneEdgeCatalogue

/-! The exact ordered-to-orbifold separating factor in (J.14). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.SimpleOneEdge

open WP WP.External WP.RandomGeometry WP.V5.Stage1.SphereEdge Finset
open scoped ENNReal

namespace OrderedSeparatingCut

variable {g n : ℕ} (q : OrderedSeparatingCut g n)

set_option maxHeartbeats 0 in
-- The proof reindexes the separating cut weights over the two orientations.
open scoped Classical in
lemma flip_preserves_true_iff : q.cut.FlipPreserves (fun _ => true) ↔ q.flip = q := by
  constructor
  · rintro ⟨V, hg, hC, hE⟩
    have h0 : V 0 = 1 := by simpa [cut, capCut, Fin.rev_zero] using hE 0 0
    have h1 : V 1 = 0 := by simpa [cut, capCut] using hE 0 1
    have hn : n = 0 := by
      by_contra hh
      let i : Fin n := ⟨0, by omega⟩
      have h := hC i
      change V (if i ∈ q.val.2 then 0 else 1) = (if i ∈ q.val.2 then 0 else 1) at h
      by_cases hi : i ∈ q.val.2 <;> simp [hi, h0, h1] at h
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := hg 0
      rw [h0] at h
      exact h
    · ext i
      exact (by have := i.isLt; omega : False).elim
  · intro h
    refine ⟨Equiv.swap (0 : Fin 2) 1, ?_, ?_, ?_⟩
    · intro c
      have he := q.flipIsomorphism.genus_eq c
      change q.flip.cut.genus (Equiv.swap (0 : Fin 2) 1 c) = q.cut.genus c at he
      rwa [h] at he
    · intro i
      have he := q.flipIsomorphism.cusp_eq i
      change Equiv.swap (0 : Fin 2) 1 (q.cut.cuspVertex i) = q.flip.cut.cuspVertex i at he
      rwa [h] at he
    · intro e j
      fin_cases j <;> simp [OrderedSeparatingCut.cut, capCut]

set_option maxHeartbeats 0 in
-- The proof reindexes the separating cut weights over the two orientations.
open scoped Classical in
lemma orientation_index : q.cut.orientationStabilizerIndex = if q.flip = q then 2 else 1 := by
  have hf : q.cut.FlipPreserves (fun _ => false) := by
    refine ⟨Equiv.refl _, ?_, ?_, ?_⟩ <;> simp
  unfold MulticurveCutData.orientationStabilizerIndex
  split_ifs with h
  · have ht := (q.flip_preserves_true_iff).2 h
    have hAll (f : Fin 1 → Bool) : q.cut.FlipPreserves f := by
      have he : (fun _ : Fin 1 => f 0) = f := funext fun i => by rw [Fin.eq_zero i]
      rw [← he]
      cases hF : f 0
      · exact hf
      · exact ht
    let e : {f : Fin 1 → Bool // q.cut.FlipPreserves f} ≃ Bool :=
      { toFun := fun f => f.val 0
        invFun := fun b => ⟨fun _ => b, hAll _⟩
        left_inv := fun f => Subtype.ext (funext fun i => by rw [Fin.eq_zero i])
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    rfl
  · have hOnly (f : {f : Fin 1 → Bool // q.cut.FlipPreserves f}) : f.val = fun _ => false := by
      funext i
      rw [Fin.eq_zero i]
      cases hF : f.val 0
      · rfl
      · have hEq : (fun _ : Fin 1 => true) = f.val := funext fun i => by rw [Fin.eq_zero i, hF]
        exact (h ((q.flip_preserves_true_iff).1 (hEq ▸ f.property))).elim
    let : Unique {f : Fin 1 → Bool // q.cut.FlipPreserves f} :=
      ⟨⟨_, hf⟩, fun f => Subtype.ext (hOnly f)⟩
    exact Nat.card_unique

end OrderedSeparatingCut

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

open scoped Classical in
abbrev SeparatingOneEdgeOrbit (g n : ℕ) := {o : T.Orbit g n 1 // (T.cut o).components = 2}

open scoped Classical in
/-- The quotient of ordered presentations is the original actual orbit. -/
def separatingOrbitOf (q : OrderedSeparatingCut g n) : SeparatingOneEdgeOrbit T g n := by
  let o := Classical.choose (T.cut_realizes q.cut q.stable q.connected q.euler)
  have h := Fintype.card_congr (Classical.choice
    (Classical.choose_spec (T.cut_realizes q.cut q.stable q.connected q.euler))).vertexEquiv
  exact ⟨o, by simpa only [q.components, Fintype.card_fin] using h.symm⟩

open scoped Classical in
def separatingOrbitOf_isomorphism (q : OrderedSeparatingCut g n) :
    q.cut.Isomorphism (T.cut (separatingOrbitOf T q).val) :=
  Classical.choice (Classical.choose_spec (T.cut_realizes q.cut q.stable q.connected q.euler))

open scoped Classical in
lemma separatingOrbitOf_surjective : Function.Surjective (separatingOrbitOf T (g:=g) (n:=n)) := by
  intro o
  obtain ⟨q, ⟨I⟩⟩ := OrderedSeparatingCut.exists_of_cut (T.cut o.val) o.property
    (T.cut_connected o.val) (T.cut_stable o.val) (T.cut_euler o.val)
  refine ⟨q, Subtype.ext ?_⟩
  exact T.cut_classifies _ _ ⟨(separatingOrbitOf_isomorphism T q).symm.trans I.symm⟩

open scoped Classical in
lemma separatingOrbitOf_eq_iff (p q : OrderedSeparatingCut g n) :
    separatingOrbitOf T p = separatingOrbitOf T q ↔ p = q ∨ p = q.flip := by
  constructor
  · intro h
    let I := separatingOrbitOf_isomorphism T p
    have J : q.cut.Isomorphism (T.cut (separatingOrbitOf T p).val)
      := h.symm ▸ separatingOrbitOf_isomorphism T q
    exact OrderedSeparatingCut.eq_or_flip_of_isomorphism (J.trans I.symm)
  · rintro (rfl|rfl)
    · rfl
    · apply Subtype.ext
      exact T.cut_classifies _ _ ⟨(separatingOrbitOf_isomorphism T _).symm.trans
        ((OrderedSeparatingCut.flipIsomorphism q).symm.trans (separatingOrbitOf_isomorphism T q))⟩

set_option maxHeartbeats 0 in
-- The proof reindexes the separating cut weights over the two orientations.
open scoped Classical in
/-- Every fixed labelled separating orbit is counted with its exact
full-orbifold weight. A symmetric closed split has one ordered label
presentation and index two. Every other split has two presentations. -/
theorem separating_one_edge_kernel_eq_half_ordered (x : ℝ) (hx : 0 ≤ x) :
    (∑ o : SeparatingOneEdgeOrbit T g n,
      (T.coefficient o.val).toReal * (T.cut o.val).volumeProduct G (fun _ => x)) =
      (1 / 2 : ℝ) * ∑ q : OrderedSeparatingCut g n, q.cut.volumeProduct G (fun _ => x) := by
  let orbit := separatingOrbitOf T (g:=g) (n:=n)
  let W (o : SeparatingOneEdgeOrbit T g n) := (T.cut o.val).volumeProduct G (fun _ => x)
  have hW (q : OrderedSeparatingCut g n) : q.cut.volumeProduct G (fun _ => x) = W (orbit q) :=
    (separatingOrbitOf_isomorphism T q).volumeProduct_eq G (fun _ => x) (fun _ => hx) q.stable
  have hFiber (q : OrderedSeparatingCut g n) :
      Finset.univ.filter (fun p => orbit p = orbit q) = {q, q.flip} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    exact separatingOrbitOf_eq_iff T p q
  have hMass (o : SeparatingOneEdgeOrbit T g n) :
      (T.coefficient o.val).toReal = ((univ.filter (fun q => orbit q = o)).card : ℝ) / 2 := by
    obtain ⟨q, rfl⟩ := separatingOrbitOf_surjective T o
    rw [hFiber]
    unfold MulticurveTopology.coefficient
    rw [← (separatingOrbitOf_isomorphism T q).orientationStabilizerIndex_eq, q.orientation_index]
    by_cases h : q.flip = q
    · simp [h]
    · have h' : q ≠ q.flip := Ne.symm h
      simp [h, h']
  calc
    _ = (1 / 2 : ℝ)* ∑ o : SeparatingOneEdgeOrbit T g n,
        ∑ q ∈ univ.filter (fun q => orbit q = o), W (orbit q) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro o _
      rw [hMass]
      have he : (∑ q ∈ univ.filter (fun q => orbit q = o), W (orbit q)) =
          (∑ _q ∈ univ.filter (fun q => orbit q = o), W o) := by
        apply sum_congr rfl
        intro q hq
        rw [(mem_filter.mp hq).2]
      rw [he, sum_const, nsmul_eq_mul]
      ring
    _ = _ := by
      simp_rw [hW]
      rw [sum_fiberwise_eq_sum_filter]
      simp

end WP.V5.Spectral.SimpleOneEdge
