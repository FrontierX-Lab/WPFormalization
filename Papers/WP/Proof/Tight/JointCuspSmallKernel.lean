import Papers.WP.Proof.Tight.JointCuspGuard

/-! For a sphere, a simple loop invisible to a normal quotient detecting
the two distinguished ends vanishes modulo all remaining peripheral loops. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspSmallKernel
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreSL WP.V5.Local.Statements
open WP.V5.CutComponentFamily CuspStraight

variable {R : CofiniteSurfaceGroup} {n k : ℕ}

lemma invariant (P : PeripheralSystem R.val n) (m : ℕ)
    (N : Subgroup (Deck R.val)) [N.Normal]
    (hN : ∀ i : Fin n, m ≤ i.val → P.generator i ∈ N)
    {a b : Deck R.val} (he : word P m a = word P m b) : a ∈ N ↔ b ∈ N := by
  have hK : Subgroup.normalClosure (CuspDefect.freeSet P m) ≤ N := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, hi, rfl⟩
    exact hN i hi
  have hConj (d x : Deck R.val) : (x ∈ N) = (d * x * d⁻¹ ∈ N) := by
    apply propext
    refine ⟨fun h => Subgroup.Normal.conj_mem inferInstance _ h d, fun h => ?_⟩
    have hh := Subgroup.Normal.conj_mem (inferInstance : N.Normal) _ h d⁻¹
    rwa [show d⁻¹ * (d * x * d⁻¹) * (d⁻¹)⁻¹ = x by group] at hh
  have hc (x y : Deck R.val) (h : CuspDefect.relation P m x y) : (x ∈ N) = (y ∈ N) := by
    rcases h with ⟨d, h|h⟩|h
    · rw [h]
      exact hConj d x
    · rw [h, ← hConj, N.inv_mem_iff]
    apply propext
    refine ⟨fun hx => ?_, fun hy => ?_⟩
    · have hr := N.mul_mem (N.inv_mem (hK h)) hx
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] using hr
    have hr := N.mul_mem (hK h) hy
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hr
  exact Iff.of_eq (congrArg (Quot.lift (fun d => d ∈ N) hc) he)

variable (N M : Subgroup (Deck R.val)) [N.Normal] [M.Normal]

lemma three (P : PeripheralSystem R.val (3 + k)) (D : ReferencePants R P 0)
    (hN : ∀ i : Fin (3 + k), 3 ≤ i.val → P.generator i ∈ N)
    (hM : ∀ i, P.generator i ∈ N → P.generator i ∈ M)
    (d : Deck R.val) (hd : Embedded d) (h : d ∈ N) : d ∈ M := by
  by_cases h₀ : d = 1
  · exact h₀ ▸ M.one_mem
  have hM' : ∀ i : Fin (3 + k), 3 ≤ i.val → P.generator i ∈ M :=
    fun i hi => hM i (hN i hi)
  rcases realize P d h₀ hd with ⟨i, he⟩ | ⟨x, rfl⟩
  · have he' : word P 3 (P.generator i) = word P 3 d :=
      congrArg (CuspDefect.projection P 3) he
    exact (invariant P 3 M hM' he').mp (hM i ((invariant P 3 N hN he').mpr h))
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  rcases CuspTrio.classify l P D (CuspGuard.singleton x.val)
    (CuspGuard.simple x) with he | ⟨i, he⟩
  · exact (invariant P 3 M hM' he).mpr M.one_mem
  exact (invariant P 3 M hM' he).mpr (hM _ ((invariant P 3 N hN he).mp h))

lemma order (i j : Fin (3 + k)) (h : i ≠ j) :
    ∃ e : Equiv.Perm (Fin (3 + k)), e 0 = i ∧ e 1 = j := by
  let f := Equiv.swap (0 : Fin (3 + k)) i
  let g := Equiv.swap (f 1) j
  have h₀ : f 0 = i := Equiv.swap_apply_left _ _
  have h₁ : i ≠ f 1 := h₀ ▸ f.injective.ne (by simp; omega)
  exact ⟨f.trans g, by rw [Equiv.trans_apply, h₀]; exact Equiv.swap_apply_of_ne_of_ne h₁ h,
    Equiv.swap_apply_left _ _⟩

theorem simple (P : PeripheralSystem R.val n) (D : ReferencePants R P 0)
    (i j : Fin n) (hne : i ≠ j)
    (hN : ∀ u, u ≠ i → u ≠ j → P.generator u ∈ N)
    (hM : ∀ u, P.generator u ∈ N → P.generator u ∈ M)
    (d : Deck R.val) (hd : Embedded d) (h : d ∈ N) : d ∈ M := by
  have hs := D.stable
  change 2 < 2 * 0 + n at hs
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  obtain ⟨e, h₀, h₁⟩ := order i j hne
  refine three N M (CuspMask.rename P e) (reindexReferencePants P e D)
    (fun u hu => hN (e u) ?_ ?_) (fun u => hM (e u)) d hd h
  · rw [← h₀]
    exact e.injective.ne (fun h' => by simp [h'] at hu)
  rw [← h₁]
  exact e.injective.ne (fun h' => by simp [h', Nat.mod_eq_of_lt (show 1 < 3 + k by omega)] at hu)

end WP.V5.GenuineChildCut.CuspSmallKernel
end
