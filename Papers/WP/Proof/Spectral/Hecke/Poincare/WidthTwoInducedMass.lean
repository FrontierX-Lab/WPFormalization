import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoRunBlocks

/-! The length of each projective interval is preserved by the first
non-unit exit or by exiting a consecutive unit-digit run. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Filter Set Matrix
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof

private theorem singleton_complement_sum {α : Type*} {f : α → ℝ} (hf : Summable f) (a : α) :
    (∑' x : {x : α // x ≠ a}, f x.val) = (∑' x, f x)-f a := by
  classical
  let e := Equiv.sumCompl (fun x : α => x = a)
  have h₁ : Summable (fun x : {x : α // x = a} => f x.val) :=
    hf.comp_injective Subtype.val_injective
  have h₂ : Summable (fun x : {x : α // x ≠ a} => f x.val) :=
    hf.comp_injective Subtype.val_injective
  have he := Summable.tsum_sum (f := f ∘ e) h₁ h₂
  change (∑' i, f (e i)) = _ at he
  rw [e.tsum_eq] at he
  let : Unique {x : α // x = a} := {
    default := ⟨a,rfl⟩
    uniq := fun x => Subtype.ext x.property }
  have hDefault : (default : {x : α // x = a}).val = a := rfl
  change (∑' x, f x) = (∑' x : {x : α // x = a}, f x.val) +
    (∑' x : {x : α // x ≠ a}, f x.val) at he
  simp [hDefault] at he
  linarith

private theorem neutral_intervals_tendsto_zero (M : ConeMatrix) (hM : PositiveConeMap M) (b : Bool) :
    Tendsto (fun n : ℕ => coneIntervalLength (M*(coneDigit 2 (b,0))^n)) atTop (𝓝 0) := by
  have hN : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have hInv : Tendsto (fun n : ℕ => (2*(n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using
      (tendsto_const_nhds.div_atTop hN :
        Tendsto (fun n : ℕ => (1:ℝ)/(2*(n:ℝ)+1)) atTop (𝓝 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hInv ?_ ?_
  · intro n
    exact (coneIntervalLength_pos (hM.mul (neutral_pow_positive_map b n))).le
  · intro n
    let N := (coneDigit 2 (b,0))^n
    have hQ := neutral_pow_positive_map b n
    have h₀ := coneColumn_mul_ge hM.column_ge_one hQ.nonneg 0
    have h₁ := coneColumn_mul_ge hM.column_ge_one hQ.nonneg 1
    simp only [one_mul] at h₀ h₁
    have hMul := mul_le_mul h₀ h₁ (zero_le_one.trans (hQ.column_ge_one 1))
      (zero_le_one.trans ((hM.mul hQ).column_ge_one 0))
    rw [neutral_columns_product b n] at hMul
    exact inv_anti₀ (by positivity) hMul

private theorem hasSum_telescoping_mass {V : ℕ → ℝ}
    (hNonneg : ∀ n, 0 ≤ V n-V (n+1)) (hV : Tendsto V atTop (𝓝 0)) :
    HasSum (fun n => V n - V (n+1)) (V 0) := by
  have hTel (n : ℕ) : (∑ j ∈ Finset.range n, (V j - V (j+1))) = V 0 - V n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,ih]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg hNonneg]
  simp only [hTel]
  simpa only [sub_zero] using tendsto_const_nhds.sub hV

private theorem hasSum_nonnegative_fibres {α β : Type*} {f : α × β → ℝ} {V : α → ℝ}
    {A : ℝ} (hf : ∀ p, 0 ≤ f p) (hFib : ∀ x, HasSum (fun y => f (x,y)) (V x)) (hV : HasSum V A) :
    HasSum f A := by
  have he : (fun x : α => ∑' y : β, f (x,y)) = V := funext (fun x => (hFib x).tsum_eq)
  have hS : Summable f := (summable_prod_of_nonneg (f := f) hf).2
    ⟨fun x => (hFib x).summable,by rw [he]; exact hV.summable⟩
  have hMass : (∑' p, f p) = A := by
    rw [hS.tsum_prod]
    change (∑' x, (fun x : α => ∑' y : β, f (x,y)) x) = _
    rw [he,hV.tsum_eq]
  exact hMass ▸ hS.hasSum

private def runFront (M : ConeMatrix) (b : Bool) (n : ℕ) : ConeMatrix :=
  M*(coneDigit 2 (b,0))^(n+1)

private def runValue (M : ConeMatrix) (b : Bool) (n : ℕ) : ℝ :=
  coneIntervalLength (runFront M b n)

private theorem runFront_positive {M : ConeMatrix} (hM : PositiveConeMap M) (b : Bool) (n : ℕ) :
    PositiveConeMap (runFront M b n) :=
  hM.mul (neutral_pow_positive_map b (n+1))

private theorem runFront_succ (M : ConeMatrix) (b : Bool) (n : ℕ) :
    runFront M b (n+1) = runFront M b n * coneDigit 2 (b,0) := by
  simp only [runFront,pow_succ _ (n+1),mul_assoc]

private theorem hasSum_runExit_fibre (M : ConeMatrix) (hM : PositiveConeMap M) (b : Bool) (n : ℕ) :
    HasSum (fun d : ExitDigit b => coneIntervalLength (runFront M b n * coneDigit 2 d.val))
      (runValue M b n-runValue M b (n+1)) := by
  let f (d : HeckeDigit) := coneIntervalLength (runFront M b n * coneDigit 2 d)
  have hC : HasSum f (runValue M b n) := hasSum_coneInterval_children _ (runFront_positive hM b n)
  have hS : Summable (fun d : ExitDigit b => f d.val) := hC.summable.comp_injective Subtype.val_injective
  have h := hS.hasSum
  have he := singleton_complement_sum (f := f) hC.summable (b,0)
  rw [hC.tsum_eq] at he
  rw [he] at h
  change HasSum (fun d : ExitDigit b => f d.val) (runValue M b n - f (b,0)) at h
  change HasSum (fun d : ExitDigit b => f d.val)
    (runValue M b n - coneIntervalLength (runFront M b (n+1)))
  rw [runFront_succ]
  exact h

private theorem hasSum_runExit (M : ConeMatrix) (hM : PositiveConeMap M) (b : Bool) :
    HasSum (fun p : ℕ × ExitDigit b =>
      coneIntervalLength (M*(coneDigit 2 (b,0))^(p.1+1)*coneDigit 2 p.2.val))
      (coneIntervalLength (M*coneDigit 2 (b,0))) := by
  let f (p : ℕ × ExitDigit b) := coneIntervalLength (runFront M b p.1 * coneDigit 2 p.2.val)
  let V := runValue M b
  have hF (p : ℕ × ExitDigit b) : 0 ≤ f p :=
    (coneIntervalLength_pos ((runFront_positive hM b p.1).mul (coneDigit_positive_map (le_refl (2:ℝ)) p.2.val))).le
  have hI (n : ℕ) : HasSum (fun d : ExitDigit b => f (n,d)) (V n - V (n+1)) :=
    hasSum_runExit_fibre M hM b n
  have hV : Tendsto V atTop (𝓝 0) :=
    (neutral_intervals_tendsto_zero M hM b).comp (tendsto_add_atTop_nat 1)
  have hn (n : ℕ) : 0 ≤ V n-V (n+1) := by
    rw [← (hI n).tsum_eq]
    exact tsum_nonneg (fun d => hF (n,d))
  have h := hasSum_nonnegative_fibres hF hI (hasSum_telescoping_mass hn hV)
  have he : V 0 = coneIntervalLength (M*coneDigit 2 (b,0)) := by
    simp [V,runValue,runFront]
  rw [he] at h
  exact h

private def digitUnitSplit : {d : HeckeDigit // d.2=0} ⊕ NonunitDigit ≃ HeckeDigit :=
  (Equiv.sumCongr (Equiv.refl _) {
      toFun := fun d => ⟨d.val,Nat.ne_of_gt d.property⟩
      invFun := fun d => ⟨d.val,Nat.pos_of_ne_zero d.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans (Equiv.sumCompl _)

private def unitDigitEquiv : Bool ≃ {d : HeckeDigit // d.2=0} where
  toFun b := ⟨(b,0),rfl⟩
  invFun d := d.val.1
  left_inv _ := rfl
  right_inv d := Subtype.ext (Prod.ext rfl d.property.symm)

private theorem digit_partition_mass (M : ConeMatrix) (hM : PositiveConeMap M) :
    (∑' d : NonunitDigit, coneIntervalLength (M*coneDigit 2 d.val)) +
      (∑' b : Bool, coneIntervalLength (M*coneDigit 2 (b,0))) = coneIntervalLength M := by
  let f (d : HeckeDigit) := coneIntervalLength (M*coneDigit 2 d)
  have hS := (hasSum_coneInterval_children M hM).summable
  have h₁ : Summable (fun d : {d : HeckeDigit // d.2=0} => f d.val) :=
    hS.comp_injective Subtype.val_injective
  have h₂ : Summable (fun d : NonunitDigit => f d.val) :=
    hS.comp_injective Subtype.val_injective
  have h := Summable.tsum_sum (f := f ∘ digitUnitSplit) h₁ h₂
  change (∑' i, f (digitUnitSplit i)) = _ at h
  rw [digitUnitSplit.tsum_eq,(hasSum_coneInterval_children M hM).tsum_eq] at h
  change coneIntervalLength M = (∑' d : {d : HeckeDigit // d.2=0}, f d.val) +
    (∑' d : NonunitDigit, f d.val) at h
  rw [← unitDigitEquiv.tsum_eq] at h
  exact (add_comm _ _).trans h.symm

theorem hasSum_cuspRunBlocks (M : ConeMatrix) (hM : PositiveConeMap M) :
    HasSum (fun b : CuspRunBlock => coneIntervalLength (M * coneWord 2 (runBlockDigits b)))
      (coneIntervalLength M) := by
  let f (b : CuspRunBlock) := coneIntervalLength (M * coneWord 2 (runBlockDigits b))
  have h₁ : Summable (f ∘ Sum.inl) := by
    have h := (hasSum_coneInterval_children M hM).summable.comp_injective
      (Subtype.val_injective (p := fun d : HeckeDigit => 0 < d.2))
    have he : f ∘ Sum.inl = (fun d : NonunitDigit => coneIntervalLength (M*coneDigit 2 d.val)) := by
      funext d
      change coneIntervalLength (M*coneWord 2 [d.val]) = _
      rw [coneWord_singleton]
    rw [he]
    exact h
  have hR (b : Bool) :
      HasSum (fun p : ℕ × ExitDigit b => f (Sum.inr ⟨b,p⟩)) (coneIntervalLength (M*coneDigit 2 (b,0))) := by
    simpa only [f,runBlockDigits,coneWord_append,coneWord_replicate,coneWord_singleton,mul_assoc] using
      hasSum_runExit M hM b
  have h₂ : Summable (f ∘ Sum.inr) :=
    (summable_sigma_of_nonneg (fun p =>
      (coneIntervalLength_pos (hM.mul (coneWord_positive_map (le_refl (2:ℝ)) (runBlockDigits (Sum.inr p))))).le)).2
      ⟨fun b => (hR b).summable,Summable.of_finite⟩
  have hRTotal : (∑' p : Σ b : Bool, ℕ × ExitDigit b, (f ∘ Sum.inr) p) =
      (∑' b : Bool, coneIntervalLength (M*coneDigit 2 (b,0))) := by
    rw [h₂.tsum_sigma]
    simp only [Function.comp_apply,fun b => (hR b).tsum_eq]
  have hLeft : (∑' b : NonunitDigit, (f ∘ Sum.inl) b) =
      (∑' b : NonunitDigit, coneIntervalLength (M*coneDigit 2 b.val)) := by
    apply tsum_congr
    intro b
    change coneIntervalLength (M*coneWord 2 [b.val]) = _
    rw [coneWord_singleton]
  have hL := HasSum.sum (f := f) h₁.hasSum h₂.hasSum
  rw [hLeft,hRTotal,digit_partition_mass M hM] at hL
  exact hL

private def blockConsEquiv (n : ℕ) : CuspRunBlock × BlockLevel n ≃ BlockLevel (n+1) where
  toFun p := ⟨p.1::p.2.val,by rw [List.length_cons,p.2.property]⟩
  invFun p := by
    rcases p with ⟨bs,h⟩
    cases bs with
    | nil => simp at h
    | cons b bs => exact ⟨b,⟨bs,Nat.succ.inj h⟩⟩
  left_inv := by rintro ⟨b,bs,h⟩; rfl
  right_inv := by
    rintro ⟨bs,h⟩
    cases bs with
    | nil => simp at h
    | cons b bs => rfl

theorem hasSum_blockLevel_length (M : ConeMatrix) (hM : PositiveConeMap M) (n : ℕ) :
    HasSum (fun bs : BlockLevel n => coneIntervalLength (M*coneWord 2 (flattenBlocks bs.val)))
      (coneIntervalLength M) := by
  induction n generalizing M with
  | zero =>
    let : Unique (BlockLevel 0) := {
      default := ⟨[],rfl⟩
      uniq := fun bs => Subtype.ext (List.length_eq_zero_iff.mp bs.property) }
    have he : (default : BlockLevel 0).val = [] := rfl
    have h := hasSum_fintype (fun bs : BlockLevel 0 => coneIntervalLength (M*coneWord 2 (flattenBlocks bs.val)))
    simpa [he,coneWord] using h
  | succ n ih =>
    rw [← (blockConsEquiv n).hasSum_iff]
    let f (p : CuspRunBlock × BlockLevel n) :=
      coneIntervalLength ((M * coneWord 2 (runBlockDigits p.1))*coneWord 2 (flattenBlocks p.2.val))
    have hf (p : CuspRunBlock × BlockLevel n) : 0 ≤ f p :=
      (coneIntervalLength_pos ((hM.mul (coneWord_positive_map (le_refl (2:ℝ)) _)).mul
        (coneWord_positive_map (le_refl (2:ℝ)) _))).le
    have hI (b : CuspRunBlock) : HasSum (fun bs : BlockLevel n => f (b,bs))
          (coneIntervalLength (M*coneWord 2 (runBlockDigits b))) := by
      change HasSum (fun bs : BlockLevel n => coneIntervalLength
        ((M*coneWord 2 (runBlockDigits b))*coneWord 2 (flattenBlocks bs.val))) _
      exact ih (M*coneWord 2 (runBlockDigits b))
        (hM.mul (coneWord_positive_map (le_refl (2:ℝ)) (runBlockDigits b)))
    have hTotal : HasSum f (coneIntervalLength M) :=
      hasSum_nonnegative_fibres hf hI (hasSum_cuspRunBlocks M hM)
    have he : ((fun bs : BlockLevel (n+1) => coneIntervalLength (M*coneWord 2 (flattenBlocks bs.val))) ∘
        (blockConsEquiv n)) = f := by
      funext p
      change coneIntervalLength (M*coneWord 2 (flattenBlocks (p.1::p.2.val))) = _
      rw [flattenBlocks_cons,coneWord_append,← mul_assoc]
    rwa [he]

#print axioms hasSum_cuspRunBlocks
#print axioms hasSum_blockLevel_length

end WP.V5.Spectral.HeckePoincareProof
