import Papers.WP.Proof.Spectral.Hecke.Poincare.WidthTwoRunBlocks
import Papers.WP.Proof.Spectral.Hecke.Poincare.ConePressure

/-! The induced exit code has a unique decoding into actual digit words.
Finite block families of total weight greater than one therefore force
divergence of the original Poincaré series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.V5.Task2.CriticalMoving

private theorem take_neutral_before_exit (d e : HeckeDigit) (h : e ≠ d) (n : ℕ) (xs : List HeckeDigit) :
    (List.replicate n d ++ e::xs).takeWhile (fun a => decide (a=d)) = List.replicate n d := by
  induction n with
  | zero => simp [h]
  | succ n ih => simp [List.replicate_succ,ih]

private theorem drop_neutral_before_exit (d e : HeckeDigit) (h : e ≠ d) (n : ℕ) (xs : List HeckeDigit) :
    (List.replicate n d ++ e::xs).dropWhile (fun a => decide (a=d)) = e::xs := by
  induction n with
  | zero => simp [h]
  | succ n ih => simp [List.replicate_succ,ih]

private theorem first_runBlock_injective (a b : CuspRunBlock) (xs ys : List HeckeDigit)
    (h : runBlockDigits a ++ xs = runBlockDigits b ++ ys) : a = b ∧ xs = ys := by
  rcases a with a|⟨a,n,c⟩ <;> rcases b with b|⟨b,m,d⟩
  · have h' : a.val::xs = b.val::ys := h
    obtain ⟨ha,hb⟩ := List.cons.inj h'
    exact ⟨congrArg Sum.inl (Subtype.ext ha),hb⟩
  · have he := congrArg List.head? h
    simp only [runBlockDigits,List.replicate_succ,List.cons_append,
      List.head?_cons,Option.some.injEq] at he
    have hd := congrArg Prod.snd he
    have ha := a.property
    omega
  · have he := congrArg List.head? h
    simp only [runBlockDigits,List.replicate_succ,List.cons_append,
      List.head?_cons,Option.some.injEq] at he
    have hc := congrArg Prod.snd he
    have hb := b.property
    omega
  · have he := congrArg List.head? h
    simp only [runBlockDigits,List.replicate_succ,List.cons_append,List.head?_cons,Option.some.injEq] at he
    have hab : a = b := congrArg Prod.fst he
    subst b
    have h' : List.replicate (n+1) (a,0) ++ c.val::xs =
        List.replicate (m+1) (a,0) ++ d.val::ys := by
      simpa only [runBlockDigits,List.append_assoc,List.singleton_append] using h
    have ht := congrArg (fun ds => ds.takeWhile (fun z => decide (z=(a,0)))) h'
    rw [take_neutral_before_exit _ _ c.property,take_neutral_before_exit _ _ d.property] at ht
    have hLen := congrArg List.length ht
    simp only [List.length_replicate,Nat.add_right_cancel_iff] at hLen
    subst m
    have hD := congrArg (fun ds => ds.dropWhile (fun z => decide (z=(a,0)))) h'
    rw [drop_neutral_before_exit _ _ c.property,drop_neutral_before_exit _ _ d.property] at hD
    obtain ⟨hcd,hxy⟩ := List.cons.inj hD
    have hCD : c = d := Subtype.ext hcd
    subst d
    exact ⟨rfl,hxy⟩

theorem flattenBlocks_injective : Function.Injective flattenBlocks := by
  intro bs
  induction bs with
  | nil =>
    intro cs h
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [flattenBlocks_nil,flattenBlocks_cons] at h
      exact ((runBlockDigits_nonempty c) (List.append_eq_nil_iff.mp h.symm).1).elim
  | cons b bs ih =>
    intro cs h
    cases cs with
    | nil =>
      rw [flattenBlocks_nil,flattenBlocks_cons] at h
      exact ((runBlockDigits_nonempty b) (List.append_eq_nil_iff.mp h).1).elim
    | cons c cs =>
      rw [flattenBlocks_cons,flattenBlocks_cons] at h
      obtain ⟨rfl,h'⟩ := first_runBlock_injective _ _ _ _ h
      exact congrArg (List.cons b) (ih h')

private def concatLevel {n : ℕ} {B : Finset (BlockLevel n)} (ws : List ↥B) : List CuspRunBlock :=
  ws.flatMap (fun b => b.val.val)

private theorem concatLevel_injective {n : ℕ} (hn : 0 < n) (B : Finset (BlockLevel n)) :
    Function.Injective (concatLevel (B := B)) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons b ys =>
      have hb : b.val.val ++ concatLevel ys = [] := h.symm
      have h₀ := congrArg List.length (List.append_eq_nil_iff.mp hb).1
      rw [b.val.property,List.length_nil] at h₀
      omega
  | cons a xs ih =>
    intro ys h
    cases ys with
    | nil =>
      have ha : a.val.val ++ concatLevel xs = [] := h
      have h₀ := congrArg List.length (List.append_eq_nil_iff.mp ha).1
      rw [a.val.property,List.length_nil] at h₀
      omega
    | cons b ys =>
      change a.val.val ++ concatLevel xs = b.val.val ++ concatLevel ys at h
      have hTake := congrArg (List.take n) h
      rw [List.take_left' a.val.property,List.take_left' b.val.property] at hTake
      have hab : a=b := Subtype.ext (Subtype.ext hTake)
      subst b
      exact congrArg (List.cons a) (ih (List.append_cancel_left h))

theorem not_poincare_of_finite_induced_block_sum {w s : ℝ}
    (hw : 2 ≤ w) (hs : 0 ≤ s) {n : ℕ} (hn : 0 < n)
    (B : Finset (BlockLevel n))
    (hB : 1 < ∑ b ∈ B, conePoincareWeight w s (flattenBlocks b.val)) :
    ¬ PoincareConverges w s := by
  classical
  rw [actual_poincare_iff_cone_summable hw hs]
  intro hConv
  let F (bs : List CuspRunBlock) := conePoincareWeight w s (flattenBlocks bs)
  let f (b : ↥B) := F b.val.val
  let g (ws : List ↥B) := flattenBlocks (concatLevel ws)
  let C := F []
  have hC : 0 < C := conePoincareWeight_pos hw s _
  let S := ∑ b : ↥B, f b
  have hS : 1 < S := by
    rw [← Finset.sum_attach] at hB
    exact hB
  have hMul (as bs : List CuspRunBlock) : F as * F bs ≤ F (as++bs) := by
    simp only [F,flattenBlocks_append]
    exact conePoincareWeight_append_lower hw hs _ _
  have hIter (ws : List ↥B) :
      C*(ws.map f).prod ≤ conePoincareWeight w s (g ws) := by
    induction ws with
    | nil => simp [g,concatLevel,C,F]
    | cons b ws ih =>
      change C*(f b * (ws.map f).prod) ≤ F (b.val.val ++ concatLevel ws)
      rw [show ∀ a b c : ℝ, a*(b*c)=b*(a*c) from fun _ _ _ => by ring]
      exact (mul_le_mul_of_nonneg_left ih (conePoincareWeight_pos hw s _).le).trans (hMul _ _)
  have hBound (m : ℕ) : C*S^m ≤ ∑' xs, conePoincareWeight w s xs := by
    let e : (Fin m → ↥B) ↪ List HeckeDigit :=
      ⟨fun r => g (List.ofFn r),flattenBlocks_injective.comp ((concatLevel_injective hn B).comp List.ofFn_injective)⟩
    calc
      _ = C * (∏ _ : Fin m, ∑ b : ↥B, f b) := by simp [S]
      _ = ∑ r : Fin m → ↥B, C * (∏ j : Fin m, f (r j)) := by
        rw [Fintype.prod_sum,Finset.mul_sum]
      _ ≤ ∑ r : Fin m → ↥B, conePoincareWeight w s (e r) := by
        apply Finset.sum_le_sum
        intro r _
        change _ ≤ conePoincareWeight w s (g (List.ofFn r))
        simpa only [List.map_ofFn,List.prod_ofFn,Function.comp_apply] using hIter (List.ofFn r)
      _ ≤ _ := by
        have hT := hConv.sum_le_tsum (Finset.univ.map e) (fun _ _ => (conePoincareWeight_pos hw s _).le)
        simpa only [Finset.sum_map] using hT
  obtain ⟨m,hGT⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hS).eventually_gt_atTop
    ((∑' xs, conePoincareWeight w s xs)/C)).exists
  have hContra := (div_lt_iff₀ hC).mp hGT
  rw [mul_comm] at hContra
  exact hContra.not_ge (hBound m)

#print axioms flattenBlocks_injective
#print axioms not_poincare_of_finite_induced_block_sum

end WP.V5.Spectral.HeckePoincareProof
