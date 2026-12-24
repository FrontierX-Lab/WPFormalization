import Papers.WP.Proof.External.IntersectionTheory
import Papers.WP.Proof.Intersection.PrimitivePositivity

/-!
# Pure and mixed comparison from the top-degree geometric equations

The zero convention follows from the pairing. The complexity argument of
`Intersection.Uniqueness` is applied directly to this pairing, so symmetry,
string, dilaton, and DVV off top degree need no geometric hypotheses.
For the mixed formula only positive kappa exponents need comparison.
The underlying family, its two base pairings, geometric DVV and positive
kappa projection formula all remain explicit inputs.
-/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing
open scoped BigOperators

/-- The pure pairing, indexed by the entire vector of exponents. -/
def pureIntegral (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℕ) : ℝ :=
  (D g d.length).integral (∏ i : Fin d.length, (D g d.length).psi i ^ d[i])

/-- This is definitionally the signed pairing from the cohomological specifications.
We use the intersection interface directly to keep volume asymptotics out of its imports. -/
def geometricPsi (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℤ) : ℝ :=
  if Stable g d.length ∧ (∀ k ∈ d, 0 ≤ k) then
    pureIntegral D g (d.map Int.toNat)
  else 0

/-- Vanishing on signed lists follows from the dimension law on natural degrees. -/
theorem geometricPsi_vanish_of_pairing (D : ∀ g n, DMClasses.{u} g n) (g : ℕ) (d : List ℤ)
    (h : ¬ Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
      d.sum ≠ 3 * (g : ℤ) - 3 + d.length) :
    geometricPsi D g d = 0 := by
  unfold geometricPsi
  by_cases hgood : Stable g d.length ∧ ∀ k ∈ d, 0 ≤ k
  · rw [ite_eq_left hgood]
    obtain ⟨hs, hn⟩ := hgood
    have hdim : d.sum ≠ 3 * (g : ℤ) - 3 + d.length := by
      rcases h with hbad | ⟨k, hk, hneg⟩ | hdim
      · exact (hbad hs).elim
      · exact (not_lt_of_ge (hn k hk) hneg).elim
      · exact hdim
    let a := d.map Int.toNat
    have hlen : a.length = d.length := List.length_map Int.toNat
    have hsum : (a.sum : ℤ) = d.sum := by
      have hm : a.map Int.ofNat = d := map_ofNat_toNat d hn
      rw [← sum_map_int, hm]
    let e : Fin a.length → ℕ := fun i => a[i]
    have he : List.ofFn e = a := List.ofFn_getElem
    have htop : 0 + ∑ i, e i ≠ dimension g a.length := by
      rw [zero_add, ← List.sum_ofFn, he, hlen]
      intro heq
      apply hdim
      rw [← hsum, heq, dimension_cast_of_stable g d.length hs]
    have hz := (D g a.length).dimension_vanish 0 e htop
    rw [pow_zero, one_mul] at hz
    exact hz
  · exact ite_eq_right hgood

/-- A nonnegative pivot suffices, and only tuples of top degree enter the induction. -/
def GeometricTopDVV (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) →
    2 ≤ complexity g (d.length + 1) →
    ((pivot : ℤ) :: d).sum = 3 * (g : ℤ) - 3 + ((pivot : ℤ) :: d).length →
    weighted (geometricPsi D) g ((pivot : ℤ) :: d) =
      dvvRHS (geometricPsi D) g pivot d

private theorem weighted_geometric_eq_aux (D : ∀ g n, DMClasses.{u} g n) (Q : PsiTheory)
    (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hDVV : GeometricTopDVV D) (h : ℕ) :
    ∀ g : ℕ, ∀ d : List ℤ, complexity g d.length = h →
      weighted (geometricPsi D) g d = weighted Q.psi g d := by
  have hv := geometricPsi_vanish_of_pairing D
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro g d he
    by_cases hst : Stable g d.length
    · by_cases hd : ∀ k ∈ d, 0 ≤ k
      · by_cases hdim : d.sum = 3 * (g : ℤ) - 3 + d.length
        · by_cases hsmall : h ≤ 1
          · have hc : (g = 0 ∧ d.length = 3) ∨ (g = 1 ∧ d.length = 1) := by
              unfold complexity at he
              unfold Stable at hst
              omega
            rcases hc with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
            · have hs : d.sum = 0 := by rw [hn] at hdim; norm_num at hdim; exact hdim
              have ht := eq_replicate_zero_of_nonneg_sum d hd hs
              rw [hn] at ht
              rw [ht]
              simp [weighted, h₀, Q.base₀]
            · obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hn
              have ha : a = 1 := by simpa using hdim
              rw [ha]
              simp [weighted, h₁, Q.base₁]
          · have hlarge : 2 ≤ h := by omega
            cases d with
            | nil =>
              simp only [Stable, List.length_nil] at hst
              simp only [List.sum_nil, List.length_nil, Nat.cast_zero] at hdim
              omega
            | cons p d =>
              have hp : 0 ≤ p := hd p (by simp)
              have hdt : ∀ k ∈ d, 0 ≤ k := fun k hk => hd k (by simp [hk])
              change 2 * g + (d.length + 1) - 2 = h at he
              have hvP := hDVV g p.toNat d hdt (by unfold complexity; omega) (by
                rw [Int.toNat_of_nonneg hp]
                exact hdim)
              have hvQ := Q.dvv g p.toNat d hdt (by unfold complexity; omega)
              rw [Int.toNat_of_nonneg hp] at hvP hvQ
              rw [hvP, hvQ]
              unfold dvvRHS
              apply congrArg₂ (· + ·)
              · apply congrArg₂ (· + ·)
                · apply Finset.sum_congr rfl
                  intro j hj
                  have hj' := Finset.mem_range.mp hj
                  apply congrArg (fun x => (2 * (d[j]! : ℝ) + 1) * x)
                  let c : List ℤ := ((p.toNat : ℤ) + d[j]! - 1) :: d.eraseIdx j
                  have hc : complexity g c.length < h := by
                    dsimp only [c]
                    simp only [List.length_cons, List.length_eraseIdx_of_lt hj']
                    unfold complexity
                    omega
                  exact ih _ hc g c rfl
                · by_cases hg : g = 0
                  · simp [hg]
                  · simp only [hg, ite_false]
                    apply congrArg (fun x : ℝ => (1 / 2) * x)
                    apply Finset.sum_congr rfl
                    intro u _hu
                    let c : List ℤ := (u : ℤ) :: ((p.toNat : ℤ) - 2 - u) :: d
                    have hc : complexity (g - 1) c.length < h := by
                      dsimp only [c]
                      simp only [List.length_cons]
                      unfold complexity
                      omega
                    exact ih _ hc (g - 1) c rfl
              · apply congrArg (fun x : ℝ => (1 / 2) * x)
                apply Finset.sum_congr rfl
                intro u _hu
                apply Finset.sum_congr rfl
                intro g₁ hg₁
                apply Finset.sum_congr rfl
                intro I _hI
                let c₁ : List ℤ := (u : ℤ) :: selected d I
                let c₂ : List ℤ := ((p.toNat : ℤ) - 2 - u) ::
                  selected d ((Finset.range d.length) \ I)
                by_cases hs₁ : Stable g₁ c₁.length
                · by_cases hs₂ : Stable (g - g₁) c₂.length
                  · have hg₁' : g₁ ≤ g := by have := Finset.mem_range.mp hg₁; omega
                    have hpart := selected_partition_length d I
                    have hc₁ : complexity g₁ c₁.length < h := by
                      dsimp only [c₁]
                      simp only [List.length_cons]
                      unfold complexity
                      dsimp only [c₁, c₂] at hs₁ hs₂
                      simp only [Stable, List.length_cons] at hs₁ hs₂
                      omega
                    have hc₂ : complexity (g - g₁) c₂.length < h := by
                      dsimp only [c₂]
                      simp only [List.length_cons]
                      unfold complexity
                      dsimp only [c₁, c₂] at hs₁ hs₂
                      simp only [Stable, List.length_cons] at hs₁ hs₂
                      omega
                    exact congrArg₂ (· * ·) (ih _ hc₁ g₁ c₁ rfl)
                      (ih _ hc₂ (g - g₁) c₂ rfl)
                  · have hzP := hv (g - g₁) c₂ (Or.inl hs₂)
                    have hzQ := Q.vanish (g - g₁) c₂ (Or.inl hs₂)
                    change weighted (geometricPsi D) g₁ c₁ *
                      weighted (geometricPsi D) (g - g₁) c₂ =
                      weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
                    simp only [weighted, hzP, hzQ, mul_zero]
                · have hzP := hv g₁ c₁ (Or.inl hs₁)
                  have hzQ := Q.vanish g₁ c₁ (Or.inl hs₁)
                  change weighted (geometricPsi D) g₁ c₁ *
                    weighted (geometricPsi D) (g - g₁) c₂ =
                    weighted Q.psi g₁ c₁ * weighted Q.psi (g - g₁) c₂
                  simp only [weighted, hzP, hzQ, mul_zero, zero_mul]
        · have hzP := hv g d (Or.inr (Or.inr hdim))
          have hzQ := Q.vanish g d (Or.inr (Or.inr hdim))
          simp [weighted, hzP, hzQ]
      · have hneg : ∃ k ∈ d, k < 0 := by push Not at hd; exact hd
        have hzP := hv g d (Or.inr (Or.inl hneg))
        have hzQ := Q.vanish g d (Or.inr (Or.inl hneg))
        simp [weighted, hzP, hzQ]
    · have hzP := hv g d (Or.inl hst)
      have hzQ := Q.vanish g d (Or.inl hst)
      simp [weighted, hzP, hzQ]

/-- Pointwise comparison, before assuming any identification of the geometric classes. -/
theorem geometricPsi_eq_of_topDVV (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hDVV : GeometricTopDVV D) :
    geometricPsi D = P.psi := by
  funext g d
  have hw := weighted_geometric_eq_aux D P h₀ h₁ hDVV (complexity g d.length) g d rfl
  exact mul_left_cancel₀ (ne_of_gt (doubleWeight_pos d)) hw

/-- The numerical theory now supplies symmetry, string, dilaton and all pivot equations. -/
theorem classicalPsiIdentities_of_topDVV (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hDVV : GeometricTopDVV D) :
    (∀ g d, (¬ Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
        d.sum ≠ 3 * (g : ℤ) - 3 + d.length) → geometricPsi D g d = 0) ∧
    (∀ g d e, d.Perm e → geometricPsi D g d = geometricPsi D g e) ∧
    geometricPsi D 0 [0, 0, 0] = 1 ∧ geometricPsi D 1 [1] = 1 / 24 ∧
    (∀ g d, Stable g d.length →
      geometricPsi D g (0 :: d) =
        ∑ j ∈ Finset.range d.length, geometricPsi D g (d.set j (d[j]! - 1))) ∧
    (∀ g d, Stable g d.length →
      geometricPsi D g (1 :: d) = (2 * (g : ℝ) - 2 + d.length) * geometricPsi D g d) ∧
    (∀ (g pivot : ℕ) (d : List ℤ), (∀ k ∈ d, 0 ≤ k) →
      2 ≤ complexity g (d.length + 1) →
      weighted (geometricPsi D) g ((pivot : ℤ) :: d) = dvvRHS (geometricPsi D) g pivot d) := by
  rw [geometricPsi_eq_of_topDVV D P h₀ h₁ hDVV]
  exact ⟨P.vanish, P.symmetry, P.base₀, P.base₁, P.string, P.dilaton, P.dvv⟩

private theorem pureIntegral_ofFn (D : ∀ g n, DMClasses.{u} g n) (g n : ℕ) (a : Fin n → ℕ) :
    pureIntegral D g (List.ofFn a) = (D g n).integral (∏ i, (D g n).psi i ^ a i) := by
  suffices ∀ d : List ℕ, List.ofFn a = d →
      pureIntegral D g d = (D g n).integral (∏ i, (D g n).psi i ^ a i) from this _ rfl
  intro d hd
  have hn : n = d.length := by
    simpa only [List.length_ofFn] using congrArg List.length hd
  subst n
  have he : a = fun i : Fin d.length => d[i] := by
    apply List.ofFn_injective
    rw [hd]
    symm
    exact List.ofFn_getElem
  subst a
  rfl

/-- On the trinion the only required input is the fundamental degree. -/
theorem geometricPsi_trinion (D : ∀ g n, DMClasses.{u} g n) :
    geometricPsi D 0 [0, 0, 0] = (D 0 3).integral 1 := by
  have h : Stable 0 ([0, 0, 0] : List ℤ).length ∧
      ∀ k ∈ ([0, 0, 0] : List ℤ), 0 ≤ k := by decide
  rw [geometricPsi, ite_eq_left h]
  change pureIntegral D 0 (List.ofFn (fun _ : Fin 3 => 0)) = _
  rw [pureIntegral_ofFn]
  simp

/-- On the once-marked torus the required input is one cotangent pairing. -/
theorem geometricPsi_torus (D : ∀ g n, DMClasses.{u} g n) :
    geometricPsi D 1 [1] = (D 1 1).integral ((D 1 1).psi 0) := by
  have h : Stable 1 ([1] : List ℤ).length ∧ ∀ k ∈ ([1] : List ℤ), 0 ≤ k := by decide
  rw [geometricPsi, ite_eq_left h]
  change pureIntegral D 1 (List.ofFn (fun _ : Fin 1 => 1)) = _
  rw [pureIntegral_ofFn]
  simp

private theorem purePairing_of_comparison (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (g n : ℕ) (d : Fin n → ℕ) (hs : Stable g n) :
    (D g n).integral (∏ i, (D g n).psi i ^ d i) = pure P g (List.ofFn d) := by
  rw [← pureIntegral_ofFn, pure, ← hpsi]
  have good : Stable g ((List.ofFn d).map Int.ofNat).length ∧
      ∀ k ∈ (List.ofFn d).map Int.ofNat, 0 ≤ k := by
    refine ⟨by simpa only [List.length_map, List.length_ofFn] using hs, ?_⟩
    intro k hk
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact Int.natCast_nonneg a
  rw [geometricPsi, ite_eq_left good]
  rw [List.map_map, show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id]

/-- The coefficient of one insertion of degree `j + 2`. -/
def insertionCoeff (j : ℕ) : ℝ := (-1 : ℝ) ^ (j + 2) / (j + 1).factorial

private def backgroundSum (P : PsiTheory) (g : ℕ) (d : List ℕ) (m : ℕ) : ℝ :=
  ∑ l ∈ backgrounds m, pure P g (d ++ backgroundDegrees l) *
    ∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial

private theorem backgroundSum_extend (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (m k : ℕ) (hk : k ≤ m) :
    (∑ l ∈ backgroundVectors m m k,
      (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
        pure P g (d ++ backgroundDegrees l)) = backgroundSum P g d k := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_backgroundVectors_zeroExtend k s (k + s) hk]
  apply Finset.sum_congr rfl
  intro l _
  rw [backgroundDegrees_zeroExtend, background_weight_zeroExtend]
  exact mul_comm _ _

private theorem count_insertion (P : PsiTheory) (g : ℕ) (d : List ℕ)
    (m : ℕ) (i : Fin m) :
    (∑ l ∈ backgrounds m, (l i : ℝ) *
      (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
      pure P g (d ++ backgroundDegrees l)) =
      insertionCoeff i.val * backgroundSum P g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  let t : Fin m → ℝ := fun j => insertionCoeff j.val
  let F : (Fin m → ℕ) → ℝ := fun l =>
    pure P g (((i.val + 2) :: d) ++ backgroundDegrees l)
  have hi : i.val + 1 ≤ m := i.isLt
  have hs := sum_background_raise i
    (show m - (i.val + 1) + (i.val + 1) ≤ m by omega) t F
  rw [Nat.sub_add_cancel hi, backgroundVectors_diagonal] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply Finset.sum_congr rfl
    intro l _
    by_cases h : 0 < l i
    · refine congrArg (fun x => (l i : ℝ) *
          (∏ j, t j ^ (l j) / (l j).factorial) * x) ?_
      have hp := ((background_cons_update_perm l i h).symm.append_left d).trans
        List.perm_middle
      exact P.symmetry g _ _ (hp.map _)
    · have hz : l i = 0 := by omega
      simp [hz]
  · exact congrArg (insertionCoeff i.val * ·)
      (backgroundSum_extend P g ((i.val + 2) :: d) m (m - (i.val + 1)) (Nat.sub_le _ _))

private theorem backgroundSum_step (P : PsiTheory) (g : ℕ) (d : List ℕ) (m : ℕ) :
    (m : ℝ) * backgroundSum P g d m =
      ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        backgroundSum P g ((i.val + 2) :: d) (m - (i.val + 1)) := by
  have hswap (i : Fin m) :
      ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        backgroundSum P g ((i.val + 2) :: d) (m - (i.val + 1)) =
      ∑ l ∈ backgrounds m, ((i.val + 1 : ℕ) : ℝ) *
        ((l i : ℝ) * (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) *
          pure P g (d ++ backgroundDegrees l)) := by
    rw [mul_assoc, ← count_insertion, Finset.mul_sum]
  simp_rw [hswap]
  rw [Finset.sum_comm]
  unfold backgroundSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  have h : ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * (l i : ℝ) = (m : ℝ) := by
    exact_mod_cast (mem_backgrounds_iff m l).mp hl
  generalize pure P g (d ++ backgroundDegrees l) = v
  generalize (∏ j : Fin m, insertionCoeff j.val ^ (l j) / (l j).factorial) = w
  rw [← h, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The mixed pairing divided by the factorial of the number of kappa factors. -/
def normalizedPairing (D : ∀ g n, DMClasses.{u} g n) (g : ℕ)
    (d : List ℕ) (m : ℕ) : ℝ :=
  mixedIntegral (D g d.length) m (fun i => d[i]) / m.factorial

/-- The one-step projection identity. The new point has exponent `j + 2` and the
kappa degree drops by `j + 1`. No finite background expansion occurs here. -/
def GeometricKappaStep (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ (g m : ℕ) (d : List ℕ), Stable g d.length → d.sum + m = dimension g d.length →
    0 < m → (m : ℝ) * normalizedPairing D g d m =
      ∑ i : Fin m, ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val *
        normalizedPairing D g ((i.val + 2) :: d) (m - (i.val + 1))

/-- A single application of the forgetful-map projection formula. The new marking
is at index zero. After multiplication by its squared cotangent class, the
boundary corrections to the old cotangent classes vanish. -/
def KappaProjection (D : ∀ g n, DMClasses.{u} g n) : Prop :=
  ∀ (g m : ℕ) (d : List ℕ), Stable g d.length →
    d.sum + (m + 1) = dimension g d.length →
    let C := D g (d.length + 1)
    mixedIntegral (D g d.length) (m + 1) (fun i => d[i]) =
      C.integral ((C.kappa₁ - C.psi 0) ^ m *
        (C.psi 0 ^ 2 * ∏ i : Fin d.length, C.psi i.succ ^ d[i]))

private theorem cancel_boundary {A : Type u} [CommRing A]
    {n : ℕ} (x : A) (f q : Fin n → A) (d : Fin n → ℕ)
    (h : ∀ i, x * f i = x * q i) :
    x * (∏ i, f i ^ d i) = x * (∏ i, q i ^ d i) := by
  have hp (i : Fin n) (k : ℕ) : x * f i ^ k = x * q i ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_right_comm, h, mul_right_comm, mul_assoc]
  suffices ∀ s : Finset (Fin n),
      x * (∏ i ∈ s, f i ^ d i) = x * (∏ i ∈ s, q i ^ d i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ← mul_assoc, hp,
      mul_right_comm, ih, mul_right_comm, mul_assoc]

/-- It suffices to know the effect of adding one marking on kappa and on each
old cotangent class after multiplication by the new squared class. -/
theorem kappaProjection_of_pullback (D : ∀ g n, DMClasses.{u} g n)
    (h : ∀ g n, Stable g n →
      ∃ f : (D g n).Carrier →+* (D g (n + 1)).Carrier,
        (∀ a, (D g n).integral ((D g n).kappa₁ * a) =
          (D g (n + 1)).integral ((D g (n + 1)).psi 0 ^ 2 * f a)) ∧
        f (D g n).kappa₁ = (D g (n + 1)).kappa₁ - (D g (n + 1)).psi 0 ∧
        ∀ i : Fin n, (D g (n + 1)).psi 0 ^ 2 * f ((D g n).psi i) =
          (D g (n + 1)).psi 0 ^ 2 * (D g (n + 1)).psi i.succ) :
    KappaProjection D := by
  intro g m d hs _
  obtain ⟨f, hpush, hk, hp⟩ := h g d.length hs
  have he := cancel_boundary ((D g (d.length + 1)).psi 0 ^ 2)
    (fun i => f ((D g d.length).psi i)) (fun i => (D g (d.length + 1)).psi i.succ)
    (fun i => d[i]) hp
  dsimp only
  unfold mixedIntegral
  rw [pow_succ', mul_assoc, hpush, map_mul f, map_pow f, hk, map_prod f]
  simp_rw [map_pow f]
  rw [mul_left_comm, he]

private theorem expand_projection {A : Type u} [CommRing A] [Algebra ℝ A]
    (I : A →ₗ[ℝ] ℝ) (x y b : A) (m : ℕ) :
    I ((x - y) ^ m * (y ^ 2 * b)) =
      ∑ i : Fin (m + 1), (-1 : ℝ) ^ i.val * (m.choose i.val : ℝ) *
        I (x ^ (m - i.val) * (y ^ (i.val + 2) * b)) := by
  rw [sub_eq_add_neg, add_comm x, add_pow, Finset.sum_mul, map_sum,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have h : (-y) ^ i.val * x ^ (m - i.val) * (m.choose i.val : A) * (y ^ 2 * b) =
      (m.choose i.val) •
        ((-1 : ℝ) ^ i.val • (x ^ (m - i.val) * (y ^ (i.val + 2) * b))) := by
    rw [nsmul_eq_mul, Algebra.smul_def, map_pow, map_neg, map_one, pow_add,
      ← neg_one_mul y, mul_pow]
    ring
  rw [h, map_nsmul, map_smul, nsmul_eq_mul, smul_eq_mul]
  ring

private theorem projection_coefficient (m j : ℕ) (hj : j ≤ m) (x : ℝ) :
    ((-1 : ℝ) ^ j * (m.choose j : ℝ) * x) / m.factorial =
      ((j + 1 : ℕ) : ℝ) * insertionCoeff j * (x / (m - j).factorial) := by
  have hs : ((j + 1 : ℕ) : ℝ) * insertionCoeff j =
      (-1 : ℝ) ^ j / j.factorial := by
    rw [insertionCoeff, Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc,
      mul_div_mul_left _ _ (by positivity), pow_add]
    norm_num
  have hf : (m.choose j : ℝ) / m.factorial =
      (1 : ℝ) / j.factorial * (1 / (m - j).factorial) := by
    simpa only [one_pow, ← mul_div_assoc, mul_one] using exponential_weight_split 1 m j hj
  rw [hs, show ((-1 : ℝ) ^ j * (m.choose j : ℝ) * x) / m.factorial =
      (-1 : ℝ) ^ j * x * ((m.choose j : ℝ) / m.factorial) by ring, hf]
  ring

/-- Expand just the pullback of kappa and simplify all factorials. -/
theorem kappaStep_of_projection (D : ∀ g n, DMClasses.{u} g n) (hproj : KappaProjection D) :
    GeometricKappaStep D := by
  intro g k d hs hd hk
  cases k with
  | zero => omega
  | succ m =>
    have h := hproj g m d hs hd
    dsimp only at h
    unfold normalizedPairing
    rw [h, ← mul_div_assoc, Nat.factorial_succ, Nat.cast_mul,
      mul_div_mul_left _ _ (by positivity), expand_projection, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [projection_coefficient m i.val (Nat.le_of_lt_succ i.isLt), Nat.succ_sub_succ_eq_sub]
    unfold mixedIntegral
    erw [Fin.prod_univ_succ]
    rfl

private theorem normalizedPairing_eq (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (hstep : GeometricKappaStep D) (g m : ℕ) :
    ∀ d : List ℕ, Stable g d.length → d.sum + m = dimension g d.length →
      normalizedPairing D g d m = backgroundSum P g d m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hs hd
    by_cases hm : m = 0
    · subst m
      have hn : ∀ k ∈ d.map Int.ofNat, 0 ≤ k := by
        intro k hk
        obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
        exact Int.natCast_nonneg a
      have hst : Stable g (d.map Int.ofNat).length := by
        simpa only [List.length_map] using hs
      have hp : pure P g d = pureIntegral D g d := by
        rw [pure, ← hpsi, geometricPsi, ite_eq_left ⟨hst, hn⟩, List.map_map,
          show Int.toNat ∘ Int.ofNat = id from rfl, List.map_id]
      simp [normalizedPairing, mixedIntegral, backgroundSum, backgrounds_zero,
        backgroundDegrees, hp, pureIntegral]
    · have hm' := Nat.pos_of_ne_zero hm
      apply mul_left_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast hm)
      rw [hstep g m d hs hd hm', backgroundSum_step]
      apply Finset.sum_congr rfl
      intro i _
      refine congrArg (fun x => ((i.val + 1 : ℕ) : ℝ) * insertionCoeff i.val * x) ?_
      apply ih (m - (i.val + 1)) (by omega)
      · simp only [Stable, List.length_cons]
        unfold Stable at hs
        omega
      · simp only [List.sum_cons, List.length_cons]
        unfold Stable at hs
        unfold dimension at hd ⊢
        omega

private theorem normalizedPairing_ofFn (D : ∀ g n, DMClasses.{u} g n)
    (g n m : ℕ) (a : Fin n → ℕ) :
    normalizedPairing D g (List.ofFn a) m = mixedIntegral (D g n) m a / m.factorial := by
  suffices ∀ d : List ℕ, List.ofFn a = d →
      normalizedPairing D g d m = mixedIntegral (D g n) m a / m.factorial from this _ rfl
  intro d hd
  have hn : n = d.length := by
    simpa only [List.length_ofFn] using congrArg List.length hd
  subst n
  have he : a = fun i : Fin d.length => d[i] := by
    apply List.ofFn_injective
    rw [hd]
    symm
    exact List.ofFn_getElem
  subst a
  rfl

/-- The full mixed transformation follows from the projection identity one marking at a time. -/
theorem mixedPairing_of_step (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (hpsi : geometricPsi D = P.psi) (hstep : GeometricKappaStep D)
    (g n : ℕ) (d : Fin n → ℕ) (hs : Stable g n) (hd : ∑ i, d i ≤ dimension g n) :
    mixedIntegral (D g n) (dimension g n - ∑ i, d i) d /
      (dimension g n - ∑ i, d i).factorial = kappaPsiSum P g (List.ofFn d) := by
  have he := normalizedPairing_eq D P hpsi hstep g (deficit g (List.ofFn d)) (List.ofFn d)
    (by simpa only [List.length_ofFn] using hs)
    (by simp only [deficit, List.sum_ofFn, List.length_ofFn, Nat.add_sub_of_le hd])
  change _ = backgroundSum P g (List.ofFn d) (deficit g (List.ofFn d))
  rw [← he, normalizedPairing_ofFn]
  simp only [deficit, List.sum_ofFn, List.length_ofFn]

/-- Reconstruct both identifications on the original family from the two base pairings,
top-degree DVV and the single-marking projection formula. -/
def intersectionRealizationOfTopDVV (D : ∀ g n, DMClasses.{u} g n) (P : PsiTheory)
    (h₀ : geometricPsi D 0 [0, 0, 0] = 1) (h₁ : geometricPsi D 1 [1] = 1 / 24)
    (hDVV : GeometricTopDVV D) (hproj : KappaProjection D) :
    IntersectionRealization.{u} P where
  classes := D
  pure_identification g n d hs _ :=
    purePairing_of_comparison D P (geometricPsi_eq_of_topDVV D P h₀ h₁ hDVV) g n d hs
  kappa_psi_transform :=
    mixedPairing_of_step D P (geometricPsi_eq_of_topDVV D P h₀ h₁ hDVV)
      (kappaStep_of_projection D hproj)

end WP.External.TopPairing
