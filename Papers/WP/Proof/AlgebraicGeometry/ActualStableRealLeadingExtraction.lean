import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCoefficient

/-! Iterated sampling on the open orthant recovers the actual weighted descendant. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}

def extract : List ℕ → (List ℝ → ℝ) →ₗ[ℝ] ℝ
  | [] => LinearMap.proj []
  | k :: d => {
    toFun f := extract d (fun L => pick k fun x => f (x :: L))
    map_add' f h := by
      change extract d (fun L => pick k
        ((fun x => f (x :: L)) + fun x => h (x :: L))) = _
      simp only [map_add]
      exact (extract d).map_add _ _
    map_smul' r f := by
      change extract d (fun L => pick k (r • fun x => f (x :: L))) = _
      simp only [map_smul, RingHom.id_apply]
      exact (extract d).map_smul _ _ }

theorem extract_cons (k : ℕ) (d : List ℕ) (f : List ℝ → ℝ) :
    extract (k :: d) f = extract d (fun L => pick k fun x => f (x :: L)) := rfl

theorem extract_congr (d : List ℕ) {f a : List ℝ → ℝ}
    (h : ∀ L, L.length = d.length → (∀ x ∈ L, 0 < x) → f L = a L) :
    extract d f = extract d a := by
  induction d generalizing f a with
  | nil => exact h [] rfl (by simp)
  | cons k d ih =>
    rw [extract_cons, extract_cons]
    refine ih fun L hl hp => pick_congr _ fun x hx => ?_
    exact h _ (by simp [hl]) (by simpa [hx] using hp)

theorem extract_const (d : List ℕ) (r : ℝ) (f : List ℝ → ℝ) :
    extract d (fun L => r * f L) = r * extract d f :=
  (extract d).map_smul r f

theorem extract_sum {ι : Type} (d : List ℕ) (I : Finset ι) (f : ι → List ℝ → ℝ) :
    extract d (fun L => ∑ i ∈ I, f i L) = ∑ i ∈ I, extract d (f i) := by
  rw [← map_sum]
  exact congrArg _ (funext fun L => (Finset.sum_apply L I f).symm)

theorem extract_block (d e : List ℕ) (he : e.length = d.length) :
    extract d (block e) = if e = d then 1 else 0 := by
  induction d generalizing e with
  | nil =>
    have : e = [] := by simpa using he
    subst e
    rfl
  | cons k d ih =>
    cases e with
    | nil => simp at he
    | cons j e =>
      rw [extract_cons]
      simp only [block_cons, pick_factor, pick_D, extract_const,
        ih e (by simpa using he), List.cons.injEq]
      split_ifs <;> simp_all

theorem weight_zero (g : ℕ) (d : List ℕ) (hd : d ∉ rows g d.length) : weight g d = 0 := by
  by_cases hs : WP.Stable g d.length
  · have hx : ∑ i, d.get i ≠ WP.dimension g d.length := by
      intro he
      exact hd (Finset.mem_image.mpr
        ⟨d.get, (WP.mem_degreeTuples_iff _ _ _).mpr he.le, List.ofFn_get d⟩)
    simpa using lower hs d.get hx
  · unfold weight WP.weighted
    rw [geometricPsi_vanish _ _ (.inl (by simpa using hs)), mul_zero]

theorem extract_W (g : ℕ) (d : List ℕ) : extract d (W g) = weight g d := by
  let I := rows g d.length
  have he := extract_congr d (f := W g)
    (a := fun L => ∑ e ∈ I, weight g e * block e L)
    (fun L h _ => by rw [W, h])
  rw [he, extract_sum d I (fun e L => weight g e * block e L)]
  rw [Finset.sum_eq_single d]
  · rw [extract_const, extract_block _ _ rfl]
    simp
  · intro e he hne
    rw [extract_const, extract_block _ _ (rows_length he)]
    simp [hne]
  · intro hd
    simp only [weight_zero _ _ hd, zero_mul]
    exact (extract d).map_zero

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
