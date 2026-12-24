import Vendor.SurfaceClassification.FiniteCyclicUnorientedRealization

/-!
Purely combinatorial coherent face orientations, with exact integer signed edge coefficients.
Independent face reversals transport orientation bits by xor.
-/

noncomputable section

namespace WP.Topology.FiniteCyclicFaceOrientation

open LeanEval.Topology.ClassificationOfSurfaces
open FiniteCyclicPresentation SurfaceCellComplex
open scoped BigOperators

/-- The two choices of face orientation, interpreted as integer signs. -/
def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_square (b : Bool) : sign b * sign b = 1 := by
  cases b <;> norm_num [sign]

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> simp_all [sign]

theorem sign_xor (a b : Bool) : sign (Bool.xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, Bool.xor]

/-- One signed occurrence contributes +1 or -1 to its edge. -/
def dartCoeff {α : Type*} [DecidableEq α] (d : SignedDart α) (e : α) : ℤ :=
  match d with
  | .pos a => if a = e then 1 else 0
  | .neg a => if a = e then -1 else 0

/-- Algebraic edge coefficient of a boundary word. -/
def coeff {α : Type*} [DecidableEq α] (w : List (SignedDart α)) (e : α) : ℤ :=
  (w.map (fun d => dartCoeff d e)).sum

@[simp]
theorem coeff_nil {α : Type*} [DecidableEq α] (e : α) : coeff [] e = 0 := rfl

@[simp]
theorem coeff_cons {α : Type*} [DecidableEq α] (d : SignedDart α)
    (w : List (SignedDart α)) (e : α) : coeff (d :: w) e = dartCoeff d e + coeff w e := rfl

theorem coeff_append {α : Type*} [DecidableEq α]
    (u v : List (SignedDart α)) (e : α) : coeff (u ++ v) e = coeff u e + coeff v e := by
  simp only [coeff, List.map_append, List.sum_append]

theorem coeff_eq_counts {α : Type*} [DecidableEq α]
    (w : List (SignedDart α)) (e : α) :
    coeff w e = (w.count (.pos e) : ℤ) - (w.count (.neg e) : ℤ) := by
  induction w with
  | nil => simp
  | cons d w ih =>
      cases d with
      | pos a =>
          by_cases h : a = e <;>
            simp [coeff_cons, dartCoeff, h, ih]
          all_goals ring
      | neg a =>
          by_cases h : a = e <;>
            simp [coeff_cons, dartCoeff, h, ih]
          all_goals ring

theorem coeff_perm {α : Type*} [DecidableEq α]
    {u v : List (SignedDart α)} (h : u.Perm v) (e : α) : coeff u e = coeff v e := by
  rw [coeff_eq_counts, coeff_eq_counts, h.count_eq, h.count_eq]

@[simp]
theorem dartCoeff_flip {α : Type*} [DecidableEq α] (d : SignedDart α) (e : α) :
    dartCoeff d.flip e = -dartCoeff d e := by
  cases d <;> simp only [dartCoeff, SignedDart.flip] <;> split_ifs <;> norm_num

theorem coeff_inverse {α : Type*} [DecidableEq α]
    (w : List (SignedDart α)) (e : α) : coeff (inverseWord w) e = -coeff w e := by
  unfold inverseWord coeff
  simp only [List.map_map, Function.comp_def, dartCoeff_flip, List.map_reverse,
    List.sum_reverse]
  induction w with
  | nil => rfl
  | cons d w ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

theorem coeff_oriented (P : FiniteCyclicPresentation) (f : P.Face) (b : Bool)
    (e : P.Edge) : coeff (P.orientedBoundary ⟨f, b⟩) e = sign b * coeff (P.boundary f) e := by
  cases b <;> simp [orientedBoundary, sign, coeff_inverse]

theorem dartCoeff_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : EdgeRelabeling α β) (d : SignedDart α) (e : α) :
    dartCoeff (r.mapDart d) (r.edgeEquiv e) = sign (r.reverse e) * dartCoeff d e := by
  cases d with
  | pos a =>
      by_cases h : a = e
      · subst a
        cases hr : r.reverse e <;> simp [EdgeRelabeling.mapDart, dartCoeff, sign, hr]
      · cases hr : r.reverse a <;>
          simp [EdgeRelabeling.mapDart, dartCoeff, r.edgeEquiv.injective.eq_iff, h, hr]
  | neg a =>
      by_cases h : a = e
      · subst a
        cases hr : r.reverse e <;> simp [EdgeRelabeling.mapDart, dartCoeff, sign, hr]
      · cases hr : r.reverse a <;>
          simp [EdgeRelabeling.mapDart, dartCoeff, r.edgeEquiv.injective.eq_iff, h, hr]

theorem coeff_relabel {α β : Type*} [DecidableEq α] [DecidableEq β]
    (r : EdgeRelabeling α β) (w : List (SignedDart α)) (e : α) :
    coeff (w.map r.mapDart) (r.edgeEquiv e) = sign (r.reverse e) * coeff w e := by
  induction w with
  | nil => simp
  | cons d w ih =>
      simp only [List.map_cons, coeff_cons, dartCoeff_relabel, ih]
      ring

/-- Signed total coefficient after choosing an orientation independently on every face. -/
def totalCoeff (P : FiniteCyclicPresentation) (ε : P.Face → Bool) (e : P.Edge) : ℤ :=
  ∑ f : P.Face, sign (ε f) * coeff (P.boundary f) e

/-- Every twice-used internal edge cancels in a coherent choice of oriented faces. -/
def Coherent (P : FiniteCyclicPresentation) : Prop :=
  ∃ ε : P.Face → Bool, ∀ e : P.Edge, P.edgeMultiplicity e = 2 → totalCoeff P ε e = 0

theorem coherent_iff_oriented_counts (P : FiniteCyclicPresentation) :
    Coherent P ↔ ∃ ε : P.Face → Bool, ∀ e : P.Edge, P.edgeMultiplicity e = 2 →
      (∑ f : P.Face, ((P.orientedBoundary ⟨f, ε f⟩).count (.pos e) : ℤ)) -
        (∑ f : P.Face, ((P.orientedBoundary ⟨f, ε f⟩).count (.neg e) : ℤ)) = 0 := by
  have h (ε : P.Face → Bool) (e : P.Edge) :
      (∑ f : P.Face, ((P.orientedBoundary ⟨f, ε f⟩).count (.pos e) : ℤ)) -
        (∑ f : P.Face, ((P.orientedBoundary ⟨f, ε f⟩).count (.neg e) : ℤ)) =
      totalCoeff P ε e := by
    rw [← Finset.sum_sub_distrib]
    simp only [← coeff_eq_counts, coeff_oriented, totalCoeff]
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨ε, fun e he => ?_⟩
    rw [h]
    exact hε e he
  · rintro ⟨ε, hε⟩
    refine ⟨ε, fun e he => ?_⟩
    rw [← h]
    exact hε e he

/-- The target orientation includes the independently chosen reversal of its stored face. -/
def pushOrientation {P Q : FiniteCyclicPresentation} (r : UnorientedPresentationIso P Q)
    (ε : P.Face → Bool) (q : Q.Face) : Bool :=
  Bool.xor (ε (r.faceEquiv.symm q)) (r.reverseFace (r.faceEquiv.symm q))

def pullOrientation {P Q : FiniteCyclicPresentation} (r : UnorientedPresentationIso P Q)
    (ε : Q.Face → Bool) (f : P.Face) : Bool :=
  Bool.xor (ε (r.faceEquiv f)) (r.reverseFace f)

theorem push_pull {P Q : FiniteCyclicPresentation} (r : UnorientedPresentationIso P Q)
    (ε : Q.Face → Bool) : pushOrientation r (pullOrientation r ε) = ε := by
  funext q
  simp only [pushOrientation, pullOrientation, r.faceEquiv.apply_symm_apply]
  cases ε q <;> cases r.reverseFace (r.faceEquiv.symm q) <;> rfl

theorem unoriented_totalCoeff {P Q : FiniteCyclicPresentation}
    (r : UnorientedPresentationIso P Q) (ε : P.Face → Bool) (a : P.Edge) :
    totalCoeff Q (pushOrientation r ε) (r.edgeEquiv a) =
      sign (r.edgeRelabeling.reverse a) * totalCoeff P ε a := by
  unfold totalCoeff
  calc
    _ = ∑ f : P.Face, sign (pushOrientation r ε (r.faceEquiv f)) *
        coeff (Q.boundary (r.faceEquiv f)) (r.edgeEquiv a) := by
      symm
      exact Fintype.sum_equiv r.faceEquiv _ _ (fun _ => rfl)
    _ = ∑ f : P.Face, sign (r.edgeRelabeling.reverse a) *
        (sign (ε f) * coeff (P.boundary f) a) := by
      apply Finset.sum_congr rfl
      intro f _
      have h := coeff_perm (r.boundary_rotated f).perm (r.edgeEquiv a)
      rw [coeff_relabel, coeff_oriented] at h
      simp only [pushOrientation, r.faceEquiv.symm_apply_apply, sign_xor]
      rw [mul_assoc, ← h]
      ring
    _ = _ := (Finset.mul_sum _ _ _).symm

theorem unoriented_coherent_iff {P Q : FiniteCyclicPresentation}
    (r : UnorientedPresentationIso P Q) : Coherent P ↔ Coherent Q := by
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨pushOrientation r ε, ?_⟩
    intro b hb
    let a := r.edgeEquiv.symm b
    have ha : r.edgeEquiv a = b := r.edgeEquiv.apply_symm_apply b
    rw [← ha, unoriented_totalCoeff]
    rw [hε a (by rw [r.edgeMultiplicity_eq, ha]; exact hb), mul_zero]
  · rintro ⟨ε, hε⟩
    refine ⟨pullOrientation r ε, ?_⟩
    intro a ha
    have h := unoriented_totalCoeff r (pullOrientation r ε) a
    rw [push_pull, hε _ (by rw [← r.edgeMultiplicity_eq]; exact ha)] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (sign_ne_zero _)

theorem signed_coherent_iff {P Q : FiniteCyclicPresentation}
    (r : SignedPresentationIso P Q) : Coherent P ↔ Coherent Q :=
  unoriented_coherent_iff (UnorientedPresentationIso.ofSignedPresentationIso r)

end WP.Topology.FiniteCyclicFaceOrientation
