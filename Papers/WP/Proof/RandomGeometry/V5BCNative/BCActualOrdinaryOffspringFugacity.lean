import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryGraftPartitionSeries

/-! The actual finite partition equation in the native arity and red-mark coefficients. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace WP.V5.Brownian.BC.OrdinaryOffspring

open Common VertexRoot CyclicReroot
open WP.V5.Brownian.BC.Geometry

/-- The original half-type partition is the coefficient series on its actual angle cells. -/
theorem ordinaryHalfPartition_eq_treeSeries (x : ℝ) :
    ordinaryHalfPartition (ENNReal.ofReal x) = treeSeries x (Real.pi / 2) := by
  classical
  unfold ordinaryHalfPartition treeSeries treeCoefficient
  rw [← ENNReal.tsum_fiberwise
    (fun s : Shape => ENNReal.ofReal x ^ s.numLeaves * cellMeasure (Real.pi / 2) s univ)
    (fun s : Shape => s.numLeaves)]
  apply tsum_congr
  intro n
  let S : Set Shape := {s | s.numLeaves = n}
  let V (s : Shape) := cellMeasure (Real.pi / 2) s univ
  change (∑' s : S, ENNReal.ofReal x ^ s.1.numLeaves * V s.1) = _
  simp_rw [show ∀ s : S, s.1.numLeaves = n from fun s => s.2]
  rw [ENNReal.tsum_mul_left, tsum_subtype S V]
  simp only [S, V, indicator_apply, mem_ofPred_eq]

private def blackRootPatchEquiv :
    (Σ s : Shape, Option (LeafNodeIndex s)) ≃ {p : PatchShape // ¬ RootPortRed p} where
  toFun a := ⟨⟨a.1, a.2.map Sum.inr⟩, by rcases a with ⟨s, r⟩; cases r <;> simp [RootPortRed]⟩
  invFun p := ⟨p.1.shape, match p.1.redLeaf with | some (.inr i) => some i | _ => none⟩
  left_inv := by rintro ⟨s, r⟩; cases r <;> rfl
  right_inv := by
    rintro ⟨⟨s, r⟩, hr⟩
    cases r with
    | none => rfl
    | some i =>
      rcases i with u | j
      · cases u
        exact (hr rfl).elim
      · rfl

open Classical in
private theorem prod_ordinary_port_fugacity (u v : ℝ≥0∞) (s : Shape)
    (red : Option (LeafNodeIndex s)) :
    (∏ i : LeafNodeIndex s, if red = some i then u else v) =
      u ^ redBit (⟨s, red.map Sum.inr⟩ : PatchShape) *
        v ^ (blackPorts (⟨s, red.map Sum.inr⟩ : PatchShape) - 1) := by
  let p : PatchShape := ⟨s, red.map Sum.inr⟩
  have hports := blackPorts_redBit p
  rw [VertexRoot.totalDegree, leafIndex_card] at hports
  have hcard : Fintype.card (LeafNodeIndex s) = s.numLeaves := by
    rw [← Nat.card_eq_fintype_card, leafNodeIndex_card]
  change blackPorts p + redBit p = s.numLeaves + 1 at hports
  cases red with
  | none =>
    have h0 : redBit p = 0 := rfl
    have hN : blackPorts p - 1 = s.numLeaves := by omega
    change (∏ i : LeafNodeIndex s, if (none : Option (LeafNodeIndex s)) = some i then u else v) =
      u ^ redBit p * v ^ (blackPorts p - 1)
    simp [h0, hN, hcard]
  | some j =>
    have h1 : redBit p = 1 := rfl
    have hN : blackPorts p = s.numLeaves := by omega
    change (∏ i : LeafNodeIndex s, if some j = some i then u else v) =
      u ^ redBit p * v ^ (blackPorts p - 1)
    rw [h1, hN, pow_one, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [Option.some.injEq, ite_true]
    congr 1
    calc
      _ = ∏ i ∈ (Finset.univ : Finset (LeafNodeIndex s)).erase j, v := by
        apply Finset.prod_congr rfl
        intro i hi
        exact ite_eq_right (fun he => (Finset.ne_of_mem_erase hi) he.symm)
      _ = v ^ (s.numLeaves - 1) := by
        rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
          Finset.card_univ, hcard]

/-- The native root arity and red-count series at the actual child partition. -/
theorem ordinaryHalfPartition_eq_offspring_fugacity (u : ℝ≥0∞) :
    ordinaryHalfPartition u = ∑' k : ℕ, ∑' e : ℕ,
      (u ^ e * ordinaryHalfPartition u ^ k) * rawBlobCoefficient e (k + 1) := by
  classical
  let v := ordinaryHalfPartition u
  let Y (p : PatchShape) := (u ^ redBit p * v ^ (blackPorts p - 1)) * patchAngularVolume p
  have hSum : ordinaryHalfPartition u = ∑' p : {p : PatchShape // ¬ RootPortRed p}, Y p := by
    conv_lhs => rw [ordinaryHalfPartition_root_series]
    let F (s : Shape) (r : Option (LeafNodeIndex s)) : ℝ≥0∞ :=
      patchAngularVolume ⟨s, r.map Sum.inr⟩ *
        ∏ i : LeafNodeIndex s, (if r = some i then u else v)
    change (∑' s : Shape, ∑' r : Option (LeafNodeIndex s), F s r) = _
    rw [← ENNReal.tsum_sigma F, ← blackRootPatchEquiv.symm.tsum_eq]
    apply tsum_congr
    intro p
    obtain ⟨⟨s, r⟩, rfl⟩ := blackRootPatchEquiv.surjective p
    rw [blackRootPatchEquiv.symm_apply_apply]
    change patchAngularVolume ⟨s, r.map Sum.inr⟩ *
      (∏ i : LeafNodeIndex s, if r = some i then u else v) = Y ⟨s, r.map Sum.inr⟩
    rw [prod_ordinary_port_fugacity]
    change patchAngularVolume ⟨s, r.map Sum.inr⟩ * _ =
      _ * patchAngularVolume ⟨s, r.map Sum.inr⟩
    exact mul_comm _ _
  conv_lhs => rw [hSum]
  rw [← ENNReal.tsum_fiberwise (fun p : {p : PatchShape // ¬ RootPortRed p} => Y p.1)
      (fun p => (blackPorts p.1 - 1, redBit p.1)), ENNReal.tsum_prod']
  apply tsum_congr
  intro k
  apply tsum_congr
  intro e
  let S : Set {p : PatchShape // ¬ RootPortRed p} :=
    {p | (blackPorts p.1 - 1, redBit p.1) = (k, e)}
  change (∑' p : S, Y p.1) = _
  have hK (p : S) : blackPorts p.1.1 - 1 = k := congrArg Prod.fst p.2
  have hE (p : S) : redBit p.1.1 = e := congrArg Prod.snd p.2
  simp only [Y, hK, hE, ENNReal.tsum_mul_left]
  congr 1
  let T : Set PatchShape := {p | blackPorts p = k + 1 ∧ redBit p = e ∧ ¬RootPortRed p}
  let eqv : S ≃ T :=
    { toFun := fun p => ⟨p.1.1, by
        have hpos := blackPorts_pos p.1.1
        exact ⟨by have := hK p; omega, hE p, p.1.2⟩⟩
      invFun := fun p => ⟨⟨p.1, p.2.2.2⟩, Prod.ext (by simp [p.2.1]) p.2.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (∑' p : S, patchAngularVolume (eqv p).1) = _
  rw [eqv.tsum_eq (fun p : T => patchAngularVolume p.1), tsum_subtype T,
    rawBlobCoefficient_eq_native]
  simp only [T, indicator_apply, mem_ofPred_eq]

end WP.V5.Brownian.BC.OrdinaryOffspring
