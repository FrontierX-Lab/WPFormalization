import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingRescaledCut

/-! Physical masses, their natural scaling, and labelled partitions under dilation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real

def mass (g : ℕ) (L : List ℝ) :=
  if 2 < 2 * g + L.length then
    L.prod * (actualWPModuliMeasure g L.length L.get Set.univ).toReal
  else 0

def dilate (r : ℝ) (L : List ℝ) := L.map (fun x => r * x)

def degree (g n : ℕ) := 2 * WP.dimension g n + n

theorem mass_ofFn (g : ℕ) (L : Fin n → ℝ) (h : 2 < 2 * g + n) :
    mass g (List.ofFn L) = (∏ i, L i) * (actualWPModuliMeasure g n L Set.univ).toReal := by
  generalize he : List.ofFn L = R
  have hl : n = R.length := by rw [← he, List.length_ofFn]
  subst n
  have he' : R.get = L := List.ofFn_injective ((List.ofFn_get R).trans he.symm)
  rw [mass, ite_eq_left h, he', ← List.prod_ofFn, he]

theorem mass_dilate (g : ℕ) (L : List ℝ) (r : ℝ) (hr : 2 ≤ r) :
    mass g (dilate r L) = r ^ degree g L.length * sheet g r L := by
  unfold sheet
  split
  next h =>
    have he : dilate r L = List.ofFn (fun i => r * L.get i) := by
      exact (congrArg (List.map (fun x => r * x)) (List.ofFn_get L).symm).trans
        List.map_ofFn
    rw [he, mass_ofFn _ _ h, degree, pow_add, scaled, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hr' : 0 < r := by linarith
    field_simp
  next h => simp [mass, dilate, h]

theorem dilate_choose (r : ℝ) (p : ℕ → Bool) (L : List ℝ) :
    choose p (dilate r L) = dilate r (choose p L) := by
  induction L generalizing p with
  | nil => rfl
  | cons x L ih =>
    cases e : p 0 <;> simp [dilate, choose_cons, e, show ∀ p,
      choose p (L.map (fun x => r * x)) = _ from ih]

theorem choose_card (p : ℕ → Bool) (L : List ℝ) :
    (choose p L).length + (choose (fun i => !p i) L).length = L.length := by
  induction L generalizing p with
  | nil => rfl
  | cons x L ih =>
    specialize ih (p ∘ Nat.succ)
    cases e : p 0 <;> simp only [choose_cons, e, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_cons, Function.comp_def] at * <;> omega

theorem degree_stable (g n : ℕ) (h : 2 < 2 * g + n) : degree g n + 6 = 6 * g + 3 * n := by
  unfold degree WP.dimension
  omega

theorem dilate_erase (r : ℝ) (L : List ℝ) (j : ℕ) :
    (dilate r L).eraseIdx j = dilate r (L.eraseIdx j) :=
  List.eraseIdx_map _ _ _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
