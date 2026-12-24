import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualSaddleAllocation

/-! Ordered cuff allocations for the actual rooted cut in (R.6). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators Classical

universe u v w z

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical

/-- Allocation of the original edge labels to ordered branches, with
exactly their prescribed incident-boundary counts. -/
def CuffAssignments {ι : Type*} (r : ℕ) (p : ι → ℕ) :=
  {f : Fin r → ι // ∀ i, Nat.card {e : Fin r // f e=i} = p i}

private def sigmaBranchFiber {ι : Type*} (p : ι → ℕ) (i : ι) :
    {a : Σ j, Fin (p j) // a.1=i} ≃ Fin (p i) where
  toFun a := cast (congrArg (fun j => Fin (p j)) a.property) a.val.2
  invFun j := ⟨⟨i,j⟩,rfl⟩
  left_inv := by rintro ⟨⟨j,m⟩,hj⟩; cases hj; rfl
  right_inv _ := rfl

private def permCuffOrder {ι : Type*} {r : ℕ} (p : ι → ℕ)
    (e : Fin r ≃ Σ i, Fin (p i)) (i : ι) : {x : Fin r // (e x).1=i} ≃ Fin (p i) :=
  (e.subtypeEquiv (fun _ => Iff.rfl)).trans (sigmaBranchFiber p i)

private def permCuffAssignment {ι : Type*} {r : ℕ} (p : ι → ℕ)
    (e : Fin r ≃ Σ i, Fin (p i)) : CuffAssignments r p :=
  ⟨fun x => (e x).1,fun i => (Nat.card_congr (permCuffOrder p e i)).trans (Nat.card_fin _)⟩

private def orderedCuffAssignmentEquiv {ι : Type*} (r : ℕ) (p : ι → ℕ) :
    (Σ f : CuffAssignments r p, ∀ i, {e : Fin r // f.val e=i} ≃ Fin (p i)) ≃
      (Fin r ≃ Σ i, Fin (p i)) where
  toFun f := (Equiv.sigmaFiberEquiv f.1.val).symm.trans (Equiv.sigmaCongrRight f.2)
  invFun e := ⟨permCuffAssignment p e,permCuffOrder p e⟩
  left_inv := by
    rintro ⟨f,e⟩
    let e' := (Equiv.sigmaFiberEquiv f.val).symm.trans (Equiv.sigmaCongrRight e)
    have hf : permCuffAssignment p e'=f := by rcases f with ⟨f,hf⟩;rfl
    refine Sigma.ext hf ?_
    apply heq_of_eq
    funext i
    apply Equiv.ext
    rintro ⟨x,hx⟩
    change cast (congrArg (fun j => Fin (p j)) hx) (e (f.val x) ⟨x,rfl⟩) = e i ⟨x,hx⟩
    cases hx
    rfl
  right_inv := by
    intro e
    apply Equiv.ext
    intro x
    change (⟨(e x).1,cast (congrArg (fun j => Fin (p j)) (rfl : (e x).1=(e x).1)) (e x).2⟩ :
      Σ i : ι, Fin (p i))=e x
    cases e x
    rfl

/-- Exact finite allocation count before the auxiliary labels are removed.
This proof permits repeated sizes and does not distinguish branches by
any choice of cusp label or genus. -/
theorem cuff_assignments_card_mul {ι : Type*} [Fintype ι] (r : ℕ) (p : ι → ℕ)
    (hr : (∑ i,p i)=r) :
    Nat.card (CuffAssignments r p)*(∏ i,(p i).factorial)=r.factorial := by
  classical
  let : Fintype (CuffAssignments r p) := by unfold CuffAssignments; infer_instance
  have hEquiv (f : CuffAssignments r p) (i : ι) : Fintype.card ({e : Fin r // f.val e=i} ≃ Fin (p i)) = (p i).factorial := by
    obtain ⟨ef⟩ := Finite.card_eq.mp ((f.property i).trans (Nat.card_fin _).symm)
    rw [Fintype.card_equiv ef]
    simpa only [Nat.card_eq_fintype_card] using congrArg Nat.factorial (f.property i)
  have hCards : Fintype.card (Fin r) = Fintype.card (Σ i, Fin (p i)) := by
    simpa only [Fintype.card_fin,Fintype.card_sigma] using hr.symm
  have h := Fintype.card_congr (orderedCuffAssignmentEquiv r p)
  rw [Fintype.card_equiv (Fintype.equivOfCardEq hCards),Fintype.card_sigma] at h
  simpa only [Nat.card_eq_fintype_card,Fintype.card_pi,hEquiv,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,Fintype.card_fin,Nat.cast_id] using h

/-- The three actual kinds of complementary vertices in the ordered R.6
presentation. Their multiplicities are obtained from one physical cut. -/
abbrev PenaltyBranchIndex {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components) :=
  Fin (planarOneBoundary D c).card ⊕ Fin (planarTwoBoundaries D c).card ⊕ Fin (positiveComplement D c).card

def penaltyBranchDegree {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components) :
    PenaltyBranchIndex D c → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 2) (complementDegree D c))

/-- The exact R.6 count of cuff allocations on the original rooted cut,
including each pair of cuffs of a two-boundary planar branch and all
parallel cuffs of the remaining actual branches. -/
theorem actual_penalty_cuff_assignments_card {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (c : Fin (T.cut o).components) (hr : 1 ≤ r)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c) :
    let D := T.cut o
    Nat.card (CuffAssignments r (penaltyBranchDegree D c)) *
      (2^(planarTwoBoundaries D c).card * ∏ i,(complementDegree D c i).factorial)=r.factorial := by
  dsimp only
  let D := T.cut o
  let I := positiveComplement D c
  have hp : ∑ i, complementDegree D c i = ∑ j ∈ I, CutGraphData.degree D j :=
    (Equiv.sum_comp I.equivFin.symm (fun j : I => CutGraphData.degree D j.val)).trans (Finset.sum_coe_sort _ _)
  have he := (actual_complement_euler T o c hr hc).1
  have hDeg : (∑ i, penaltyBranchDegree D c i) = r := by
    simpa [penaltyBranchDegree,Fintype.sum_sum_type,hp,mul_comm,add_assoc] using he.symm
  simpa [penaltyBranchDegree,Fintype.prod_sum_type] using
    cuff_assignments_card_mul r (penaltyBranchDegree D c) hDeg

/-- An ordering of the actual components inside each of the three types.
All orders are retained, even when several branches have identical type
and contain no cusps. -/
def PenaltyComplementOrdering {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components) :=
  ((planarOneBoundary D c) ≃ Fin (planarOneBoundary D c).card) ×
  ((planarTwoBoundaries D c) ≃ Fin (planarTwoBoundaries D c).card) ×
  ((positiveComplement D c) ≃ Fin (positiveComplement D c).card)

theorem penalty_complement_ordering_card {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components) :
    Nat.card (PenaltyComplementOrdering D c) =
      (planarOneBoundary D c).card.factorial * (planarTwoBoundaries D c).card.factorial *
        (positiveComplement D c).card.factorial := by
  classical
  rw [PenaltyComplementOrdering, Nat.card_prod, Nat.card_prod]
  simp only [Nat.card_eq_fintype_card,Fintype.card_equiv (planarOneBoundary D c).equivFin,
    Fintype.card_equiv (planarTwoBoundaries D c).equivFin,Fintype.card_equiv (positiveComplement D c).equivFin,
    Fintype.card_coe,mul_assoc]

/-- Dividing out the auxiliary edge labels and the three component
orders gives exactly the original divisor in R.5–R.6 for each actual shape. -/
theorem actual_penalty_ordered_label_factor {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (c : Fin (T.cut o).components) (hr : 1 ≤ r)
    (hc : ∀ e : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (e,b)=c) :
    let D := T.cut o
    (Nat.card (CuffAssignments r (penaltyBranchDegree D c)):ℝ) /
      ((r.factorial:ℝ)*(Nat.card (PenaltyComplementOrdering D c):ℝ)) =
      (allocationDivisor (planarOneBoundary D c).card (planarTwoBoundaries D c).card
        (positiveComplement D c).card (complementDegree D c))⁻¹ := by
  dsimp only
  let D := T.cut o
  let l := (planarOneBoundary D c).card
  let v₀ := (planarTwoBoundaries D c).card
  let w₀ := (positiveComplement D c).card
  let p := complementDegree D c
  let F : ℝ := Nat.card (CuffAssignments r (penaltyBranchDegree D c))
  let W : ℝ := 2^v₀ * ∏ i, ((p i).factorial:ℝ)
  let A : ℝ := (l.factorial:ℝ)*(v₀.factorial:ℝ)*(w₀.factorial:ℝ)
  have hCard : F*W = r.factorial := by
    dsimp only [F,W,p,v₀]
    exact_mod_cast actual_penalty_cuff_assignments_card T o c hr hc
  have hOrder : (Nat.card (PenaltyComplementOrdering D c):ℝ)=A := by
    dsimp only [A,l,v₀,w₀]
    exact_mod_cast penalty_complement_ordering_card D c
  have hDiv : allocationDivisor l v₀ w₀ p = A*W := by
    dsimp only [A,W,allocationDivisor]
    push_cast
    ring
  have hA : 0 < A := by dsimp only [A]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hrpos : 0 < (r.factorial:ℝ) := by positivity
  change F / ((r.factorial:ℝ)*(Nat.card (PenaltyComplementOrdering D c):ℝ)) =
    (allocationDivisor l v₀ w₀ p)⁻¹
  rw [hOrder,hDiv]
  field_simp [hA.ne',hW.ne',hrpos.ne']
  exact hCard

end WP.V5.DenseGeometry
