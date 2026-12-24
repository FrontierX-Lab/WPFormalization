import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Sheaves.Functors

/-! Split the literal ordered Čech indices according to whether the last
member of the cover is present. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory TopologicalSpace Opposite

namespace WP.AlgebraicGeometry.AffineH1

private abbrev Tuple (m n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}

private def omitLast {m n : ℕ} (s : Tuple m n) : Tuple (m + 1) n :=
  ⟨Fin.castSucc ∘ s.val, Fin.strictMono_castSucc.comp s.property⟩

private def appendLast {m n : ℕ} (s : Tuple m n) : Tuple (m + 1) (n + 1) :=
  ⟨Fin.snoc (Fin.castSucc ∘ s.val) (Fin.last m), by
    intro a
    refine Fin.lastCases (fun b h => (not_lt_of_ge (Fin.le_last b) h).elim) ?_ a
    intro a b
    refine Fin.lastCases ?_ (fun b h => ?_) b
    · intro _
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      exact Fin.castSucc_lt_last _
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact Fin.strictMono_castSucc (s.property (Fin.castSucc_lt_castSucc_iff.mp h))⟩

private theorem appendLast_castSucc {m n : ℕ} (s : Tuple m n) (i : Fin (n + 1)) :
    (appendLast s).val i.castSucc = (s.val i).castSucc := by
  exact Fin.snoc_castSucc (α := fun _ => Fin (m + 1)) (Fin.last m) (Fin.castSucc ∘ s.val) i

private theorem appendLast_last {m n : ℕ} (s : Tuple m n) :
    (appendLast s).val (Fin.last (n + 1)) = Fin.last m := by
  exact Fin.snoc_last (α := fun _ => Fin (m + 1)) (Fin.last m) (Fin.castSucc ∘ s.val)

private theorem last_ne_of_prefix {m n : ℕ} (s : Tuple (m + 1) n)
    (h : s.val (Fin.last n) ≠ Fin.last m) (i : Fin (n + 1)) :
    s.val i < Fin.last m :=
  (s.property.monotone (Fin.le_last i)).trans_lt (Fin.lt_last_iff_ne_last.mpr h)

private def removeAbsentLast {m n : ℕ} (s : Tuple (m + 1) n)
    (h : s.val (Fin.last n) ≠ Fin.last m) : Tuple m n :=
  ⟨fun i => Fin.castLT (s.val i) (last_ne_of_prefix s h i), fun _a _b hab => s.property hab⟩

private theorem omitLast_removeAbsentLast {m n : ℕ} (s : Tuple (m + 1) n)
    (h : s.val (Fin.last n) ≠ Fin.last m) :
    omitLast (removeAbsentLast s h) = s := by
  apply Subtype.ext
  funext i
  exact Fin.ext rfl

private theorem removeAbsentLast_omitLast {m n : ℕ} (s : Tuple m n)
    (h : (omitLast s).val (Fin.last n) ≠ Fin.last m) :
    removeAbsentLast (omitLast s) h = s := by
  apply Subtype.ext
  funext i
  exact Fin.ext rfl

private def removePresentLast {m n : ℕ} (s : Tuple (m + 1) (n + 1))
    (h : s.val (Fin.last (n + 1)) = Fin.last m) : Tuple m n :=
  ⟨fun i => Fin.castLT (s.val i.castSucc) (show s.val i.castSucc < Fin.last m from by
      rw [← h]
      exact s.property (Fin.castSucc_lt_last i)),
    fun _a _b hab => s.property (Fin.castSucc_lt_castSucc_iff.mpr hab)⟩

private theorem appendLast_removePresentLast {m n : ℕ} (s : Tuple (m + 1) (n + 1))
    (h : s.val (Fin.last (n + 1)) = Fin.last m) :
    appendLast (removePresentLast s h) = s := by
  apply Subtype.ext
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · exact (appendLast_last _).trans h.symm
  · rw [appendLast_castSucc]
    exact Fin.ext rfl

private theorem removePresentLast_appendLast {m n : ℕ} (s : Tuple m n)
    (h : (appendLast s).val (Fin.last (n + 1)) = Fin.last m) :
    removePresentLast (appendLast s) h = s := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  change ((appendLast s).val i.castSucc).val = (s.val i).val
  exact congrArg (fun j : Fin (m + 1) => j.val) (appendLast_castSucc s i)

private def face {m n : ℕ} (i : Fin (n + 2)) (s : Tuple m (n + 1)) : Tuple m n :=
  ⟨s.val ∘ i.succAbove, s.property.comp (Fin.strictMono_succAbove i)⟩

private theorem face_omitLast {m n : ℕ} (i : Fin (n + 2)) (s : Tuple m (n + 1)) :
    face i (omitLast s) = omitLast (face i s) := rfl

private theorem face_appendLast_last {m n : ℕ} (s : Tuple m n) :
    face (Fin.last (n + 1)) (appendLast s) = omitLast s := by
  apply Subtype.ext
  funext i
  change (appendLast s).val ((Fin.last (n + 1)).succAbove i) = (s.val i).castSucc
  rw [Fin.succAbove_last, appendLast_castSucc]

private theorem succAbove_castSucc_castSucc {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    i.castSucc.succAbove j.castSucc = (i.succAbove j).castSucc := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_castSucc_of_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ h]
  · rw [Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    exact Fin.ext rfl

private theorem face_appendLast_castSucc {m n : ℕ} (i : Fin (n + 2))
    (s : Tuple m (n + 1)) :
    face i.castSucc (appendLast s) = appendLast (face i s) := by
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change (appendLast s).val (i.castSucc.succAbove (Fin.last (n + 1))) =
      (appendLast (face i s)).val (Fin.last (n + 1))
    rw [Fin.succAbove_ne_last_last (Fin.castSucc_lt_last i).ne, appendLast_last, appendLast_last]
  · change (appendLast s).val (i.castSucc.succAbove j.castSucc) =
      (appendLast (face i s)).val j.castSucc
    rw [succAbove_castSucc_castSucc, appendLast_castSucc, appendLast_castSucc]
    rfl

private abbrev jointOpen {X : TopCat.{0}} {m n : ℕ} (U : Fin m → Opens X) (s : Tuple m n) :
    Opens X := ⨅ j, U (s.val j)

private abbrev beforeLast {X : TopCat.{0}} {m : ℕ} (U : Fin (m + 1) → Opens X) :
    Fin m → Opens X := U ∘ Fin.castSucc

private abbrev meetLast {X : TopCat.{0}} {m : ℕ} (U : Fin (m + 1) → Opens X) :
    Fin m → Opens X := fun j => U j.castSucc ⊓ U (Fin.last m)

private theorem jointOpen_omitLast {X : TopCat.{0}} {m n : ℕ}
    (U : Fin (m + 1) → Opens X) (s : Tuple m n) :
    jointOpen U (omitLast s) = jointOpen (beforeLast U) s := rfl

private theorem jointOpen_appendLast {X : TopCat.{0}} {m n : ℕ}
    (U : Fin (m + 1) → Opens X) (s : Tuple m n) :
    jointOpen U (appendLast s) = jointOpen (meetLast U) s := by
  apply le_antisymm
  · apply le_iInf
    intro j
    apply le_inf
    · exact (iInf_le _ j.castSucc).trans_eq (congrArg U (appendLast_castSucc s j))
    · exact (iInf_le _ (Fin.last (n + 1))).trans_eq (congrArg U (appendLast_last s))
  · apply le_iInf
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change _ ≤ U ((appendLast s).val (Fin.last (n + 1)))
      rw [appendLast_last]
      exact (iInf_le _ 0).trans inf_le_right
    · change _ ≤ U ((appendLast s).val i.castSucc)
      rw [appendLast_castSucc]
      exact (iInf_le _ i).trans inf_le_left

section Cochains

variable {R : Type} [CommRing R] {X : TopCat.{0}} {m : ℕ}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Fin (m + 1) → Opens X)

private abbrev C (V : Fin m → Opens X) (n : ℕ) := (actualFiniteOrderedCechComplex F V).X n
private abbrev E (n : ℕ) := (actualFiniteOrderedCechComplex F U).X n

private abbrev componentRestrict {V W : Opens X} (h : V ≤ W) :
    F.obj.obj (op W) →ₗ[R] F.obj.obj (op V) := (F.obj.map (homOfLE h).op).hom

private theorem componentRestrict_trans {V W T : Opens X} (h : V ≤ W) (k : W ≤ T)
    (x : F.obj.obj (op T)) :
    componentRestrict F h (componentRestrict F k x) = componentRestrict F (h.trans k) x := by
  have hComp : (homOfLE k).op ≫ (homOfLE h).op = (homOfLE (h.trans k)).op :=
    Subsingleton.elim _ _
  change ((F.obj.map (homOfLE k).op) ≫ (F.obj.map (homOfLE h).op)).hom x = _
  rw [← F.obj.map_comp, hComp]

private theorem componentRestrict_refl {V : Opens X} (x : F.obj.obj (op V)) :
    componentRestrict F le_rfl x = x := by
  have h : (homOfLE (show V ≤ V from le_rfl)).op = 𝟙 (op V) := Subsingleton.elim _ _
  exact (congrArg (fun f => (F.obj.map f).hom x) h).trans
    (ConcreteCategory.congr_hom (F.obj.map_id (op V)) x)

private theorem componentRestrict_eq_of_jointTuple_eq {l n : ℕ} (V : Fin l → Opens X)
    (x : (actualFiniteOrderedCechComplex F V).X n) {s t : Tuple l n} (e : s = t)
    {W : Opens X} (h : W ≤ jointOpen V s) (k : W ≤ jointOpen V t) :
    componentRestrict F h (x s) = componentRestrict F k (x t) := by
  subst t
  rfl

private def beforeLastRestrict (n : ℕ) : E F U n →ₗ[R] C F (beforeLast U) n where
  toFun x s := x (omitLast s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def lastComponent (n : ℕ) : E F U (n + 1) →ₗ[R] C F (meetLast U) n where
  toFun x s := componentRestrict F (jointOpen_appendLast U s).ge (x (appendLast s))
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

private theorem beforeLastRestrict_d (n : ℕ) (x : E F U n) :
    beforeLastRestrict F U (n + 1) ((actualFiniteOrderedCechComplex F U).d n (n + 1) x) =
      (actualFiniteOrderedCechComplex F (beforeLast U)).d n (n + 1)
        (beforeLastRestrict F U n x) := by
  funext s
  change (actualFiniteOrderedCechComplex F U).d n (n + 1) x (omitLast s) = _
  rw [actualFiniteOrderedCechComplex_d_apply, actualFiniteOrderedCechComplex_d_apply]
  rfl

private theorem lastComponent_d_of_vanish (n : ℕ) (x : E F U (n + 1))
    (hx : beforeLastRestrict F U (n + 1) x = 0) :
    lastComponent F U (n + 1) ((actualFiniteOrderedCechComplex F U).d (n + 1) (n + 2) x) =
      (actualFiniteOrderedCechComplex F (meetLast U)).d n (n + 1)
        (lastComponent F U n x) := by
  funext s
  change componentRestrict F (jointOpen_appendLast U s).ge
      ((actualFiniteOrderedCechComplex F U).d (n + 1) (n + 2) x (appendLast s)) = _
  rw [actualFiniteOrderedCechComplex_d_apply, actualFiniteOrderedCechComplex_d_apply,
    Fin.sum_univ_castSucc]
  simp only [map_add, map_sum, map_zsmul]
  have hZero : x (face (Fin.last (n + 2)) (appendLast s)) = 0 := by
    have hz : x (omitLast s) = 0 := congrFun hx s
    exact (congrArg (fun e : Tuple (m + 1) (n + 1) => x e = 0)
      (face_appendLast_last s)).mpr hz
  change (∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.castSucc.val) •
      componentRestrict F _ (componentRestrict F _ (x (face i.castSucc (appendLast s))))) +
      ((-1 : ℤ) ^ (Fin.last (n + 2)).val) •
        componentRestrict F _ (componentRestrict F _ (x (face (Fin.last (n + 2)) (appendLast s)))) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) •
        componentRestrict F _ (componentRestrict F _ (x (appendLast (face i s))))
  have hv : componentRestrict F (show jointOpen U (appendLast s) ≤
      jointOpen U (face (Fin.last (n + 2)) (appendLast s)) from
      le_iInf fun j => iInf_le _ ((Fin.last (n + 2)).succAbove j))
      (x (face (Fin.last (n + 2)) (appendLast s))) = 0 := by
    rw [hZero, map_zero]
  rw [hv, map_zero, zsmul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [componentRestrict_trans, componentRestrict_trans]
  exact congrArg (((-1 : ℤ) ^ i.val) • ·)
    (componentRestrict_eq_of_jointTuple_eq F U x (face_appendLast_castSucc i s) _ _)

private def extendBeforeLast (n : ℕ) (x : C F (beforeLast U) n) : E F U n := by
  classical
  intro s
  exact if h : s.val (Fin.last n) ≠ Fin.last m
    then componentRestrict F
      (show jointOpen U s ≤ jointOpen (beforeLast U) (removeAbsentLast s h) from
        (congrArg (jointOpen U) (omitLast_removeAbsentLast s h)).ge)
      (x (removeAbsentLast s h))
    else 0

private theorem beforeLastRestrict_extendBeforeLast (n : ℕ) (x : C F (beforeLast U) n) :
    beforeLastRestrict F U n (extendBeforeLast F U n x) = x := by
  funext s
  have h : (omitLast s).val (Fin.last n) ≠ Fin.last m := (Fin.castSucc_lt_last _).ne
  change (extendBeforeLast F U n x) (omitLast s) = x s
  simp only [extendBeforeLast, dite_eq_left h]
  exact (componentRestrict_eq_of_jointTuple_eq F (beforeLast U) x
    (removeAbsentLast_omitLast s h) _ le_rfl).trans (componentRestrict_refl F _)

private theorem jointOpen_presentLast {n : ℕ} (s : Tuple (m + 1) (n + 1))
    (h : s.val (Fin.last (n + 1)) = Fin.last m) :
    jointOpen U s = jointOpen (meetLast U) (removePresentLast s h) := by
  exact (congrArg (jointOpen U) (appendLast_removePresentLast s h)).symm.trans
    (jointOpen_appendLast U _)

private def extendLast (n : ℕ) (x : C F (meetLast U) n) : E F U (n + 1) := by
  classical
  intro s
  exact if h : s.val (Fin.last (n + 1)) = Fin.last m
    then componentRestrict F (jointOpen_presentLast U s h).le (x (removePresentLast s h))
    else 0

private theorem beforeLastRestrict_extendLast (n : ℕ) (x : C F (meetLast U) n) :
    beforeLastRestrict F U (n + 1) (extendLast F U n x) = 0 := by
  funext s
  have h : (omitLast s).val (Fin.last (n + 1)) ≠ Fin.last m := (Fin.castSucc_lt_last _).ne
  change extendLast F U n x (omitLast s) = 0
  simp only [extendLast, dite_eq_right h]

private theorem lastComponent_extendLast (n : ℕ) (x : C F (meetLast U) n) :
    lastComponent F U n (extendLast F U n x) = x := by
  funext s
  change componentRestrict F (jointOpen_appendLast U s).ge
    (extendLast F U n x (appendLast s)) = x s
  simp only [extendLast, dite_eq_left (appendLast_last s), componentRestrict_trans]
  exact (componentRestrict_eq_of_jointTuple_eq F (meetLast U) x
    (removePresentLast_appendLast s (appendLast_last s)) _ le_rfl).trans
    (componentRestrict_refl F _)

private theorem lastComponent_eq_zero_of_components_eq_zero (n : ℕ)
    (x : E F U (n + 1)) (hx : beforeLastRestrict F U (n + 1) x = 0)
    (hLast : lastComponent F U n x = 0) : x = 0 := by
  funext s
  by_cases h : s.val (Fin.last (n + 1)) = Fin.last m
  · let v := removePresentLast s h
    have hv : componentRestrict F (jointOpen_appendLast U v).ge (x (appendLast v)) = 0 :=
      congrFun hLast v
    have hr := congrArg (componentRestrict F (jointOpen_appendLast U v).le) hv
    rw [componentRestrict_trans, componentRestrict_refl, map_zero] at hr
    have e : appendLast v = s := appendLast_removePresentLast s h
    exact (congrArg (fun t : Tuple (m + 1) (n + 1) => x t = 0) e).mp hr
  · let v := removeAbsentLast s h
    have hv : x (omitLast v) = 0 := congrFun hx v
    have e : omitLast v = s := omitLast_removeAbsentLast s h
    exact (congrArg (fun t : Tuple (m + 1) (n + 1) => x t = 0) e).mp hv

end Cochains

section Exactness

variable {R : Type} [CommRing R] {X : TopCat.{0}}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X)

private abbrev D {m : ℕ} (U : Fin m → Opens X) (n : ℕ) :=
  (actualFiniteOrderedCechComplex F U).d n (n + 1)

private abbrev ExactAt {m : ℕ} (U : Fin m → Opens X) (n : ℕ) : Prop :=
  Function.Exact (fun x => D F U n x) (fun x => D F U (n + 1) x)

private theorem orderedCech_d_sq {m : ℕ} (U : Fin m → Opens X) (n : ℕ)
    (x : (actualFiniteOrderedCechComplex F U).X n) : D F U (n + 1) (D F U n x) = 0 :=
  ConcreteCategory.congr_hom ((actualFiniteOrderedCechComplex F U).d_comp_d n (n + 1) (n + 2)) x

private theorem exactAt_succ_of_faceExact {m : ℕ}
    (U : Fin (m + 1) → Opens X) (n : ℕ)
    (eqV : ExactAt F (beforeLast U) (n + 1))
    (eqW : ExactAt F (meetLast U) n) : ExactAt F U (n + 1) := by
  let V := beforeLast U
  let W := meetLast U
  intro z
  constructor
  · intro hz
    change D F U (n + 2) z = 0 at hz
    have hzV : D F V (n + 2) (beforeLastRestrict F U (n + 2) z) = 0 := by
      rw [← beforeLastRestrict_d, hz, map_zero]
    obtain ⟨a,ha⟩ := (eqV (beforeLastRestrict F U (n + 2) z)).mp hzV
    change D F V (n + 1) a = beforeLastRestrict F U (n + 2) z at ha
    let x := extendBeforeLast F U (n + 1) a
    let y := z - D F U (n + 1) x
    have hyV : beforeLastRestrict F U (n + 2) y = 0 := by
      change beforeLastRestrict F U (n + 2)
        (z - D F U (n + 1) (extendBeforeLast F U (n + 1) a)) = 0
      rw [map_sub, beforeLastRestrict_d, beforeLastRestrict_extendBeforeLast, ha, sub_self]
    have hy : D F U (n + 2) y = 0 := by
      change D F U (n + 2) (z - D F U (n + 1) x) = 0
      rw [map_sub, hz, orderedCech_d_sq, sub_zero]
    have hyW : D F W (n + 1) (lastComponent F U (n + 1) y) = 0 := by
      rw [← lastComponent_d_of_vanish F U (n + 1) y hyV, hy, map_zero]
    obtain ⟨b,hb⟩ := (eqW (lastComponent F U (n + 1) y)).mp hyW
    change D F W n b = lastComponent F U (n + 1) y at hb
    let w := extendLast F U n b
    have hwV : beforeLastRestrict F U (n + 1) w = 0 :=
      beforeLastRestrict_extendLast F U n b
    have hwW : lastComponent F U n w = b := lastComponent_extendLast F U n b
    have hvV : beforeLastRestrict F U (n + 2) (y - D F U (n + 1) w) = 0 := by
      rw [map_sub, hyV, beforeLastRestrict_d, hwV, map_zero, sub_self]
    have hvW : lastComponent F U (n + 1) (y - D F U (n + 1) w) = 0 := by
      rw [map_sub, lastComponent_d_of_vanish F U n w hwV, hwW, hb, sub_self]
    have hv := lastComponent_eq_zero_of_components_eq_zero F U (n + 1)
      (y - D F U (n + 1) w) hvV hvW
    refine ⟨x + w, ?_⟩
    change D F U (n + 1) (x + w) = z
    rw [map_add, ← sub_eq_zero.mp hv]
    change D F U (n + 1) x + (z - D F U (n + 1) x) = z
    abel
  · rintro ⟨b,rfl⟩
    exact orderedCech_d_sq F U (n + 1) b

set_option maxHeartbeats 1250000 in
-- Removing the last index from the family and its intersection family drives the induction.
/-- For a class of opens closed under intersection, degree-one exactness
for every finite family implies exactness in every positive degree on the
same literal ordered Čech complex. The families may cover a proper open. -/
theorem actualFiniteOrderedCechComplex_exact_of_exactOneOnIntersections
    (P : Opens X → Prop) (hInf : ∀ V W, P V → P W → P (V ⊓ W))
    (hOne : ∀ (m : ℕ) (V : Fin m → Opens X), (∀ i, P (V i)) → ExactAt F V 0)
    (m : ℕ) (U : Fin m → Opens X) (hU : ∀ i, P (U i)) (n : ℕ) :
    ExactAt F U n := by
  induction m generalizing n with
  | zero =>
    intro z
    constructor
    · intro _
      let : Subsingleton ((actualFiniteOrderedCechComplex F U).X (n + 1)) :=
        actualFiniteOrderedCechComplex_bounded F U _ (Nat.zero_le _)
      exact ⟨0, Subsingleton.elim _ _⟩
    · rintro ⟨b,rfl⟩
      exact orderedCech_d_sq F U n b
  | succ m ih =>
    cases n with
    | zero => exact hOne _ U hU
    | succ n =>
      have eqV := ih (beforeLast U) (fun i => hU i.castSucc) (n + 1)
      have eqW := ih (meetLast U) (fun i => hInf _ _ (hU i.castSucc) (hU (Fin.last m))) n
      exact exactAt_succ_of_faceExact F U n eqV eqW

set_option maxHeartbeats 900000 in
-- Only the intersection families need degree-one exactness for positive degrees greater than one.
/-- The original ordered complex is exact above degree one when
degree-one exactness holds for all finite families contained in any
one original chart of the cover. -/
theorem actualFiniteOrderedCechComplex_exact_above_one_of_local_exactOne
    (P : Opens X → Prop)
    (hOne : ∀ W, P W → ∀ (m : ℕ) (V : Fin m → Opens X),
      (∀ i, V i ≤ W) → ExactAt F V 0)
    (m : ℕ) (U : Fin m → Opens X) (hU : ∀ i, P (U i)) (n : ℕ) :
    ExactAt F U (n + 1) := by
  induction m with
  | zero =>
    intro z
    constructor
    · intro _
      let : Subsingleton ((actualFiniteOrderedCechComplex F U).X (n + 2)) :=
        actualFiniteOrderedCechComplex_bounded F U _ (Nat.zero_le _)
      exact ⟨0, Subsingleton.elim _ _⟩
    · rintro ⟨b, rfl⟩
      exact orderedCech_d_sq F U (n + 1) b
  | succ m ih =>
    let W := U (Fin.last m)
    apply exactAt_succ_of_faceExact F U n
    · exact ih (beforeLast U) (fun i => hU i.castSucc)
    · exact actualFiniteOrderedCechComplex_exact_of_exactOneOnIntersections F
        (fun V => V ≤ W) (fun V _ hV _ => inf_le_left.trans hV)
        (hOne W (hU (Fin.last m))) m (meetLast U) (fun _ => inf_le_right) n

end Exactness

section OpenRestriction

open _root_.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {m : ℕ}
    (F : TopCat.Sheaf (ModuleCat.{0} R) X) (U : Fin m → X.Opens)

private abbrev V := iSup U
private abbrev j := (V U).ι
private abbrev W (i : Fin m) := j U ⁻¹ᵁ U i
private abbrev G := ((j U).isOpenEmbedding.sheafPullback (ModuleCat.{0} R)).obj F

private theorem jointOpen_preimage_image {n : ℕ} (s : Tuple m n) :
    j U ''ᵁ jointOpen (W U) s = jointOpen U s := by
  have hw : jointOpen (W U) s = j U ⁻¹ᵁ jointOpen U s := by
    apply Opens.ext
    ext z
    simp [jointOpen, W, Opens.coe_iInf]
  rw [hw, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr ((iInf_le (fun k => U (s.val k)) 0).trans (le_iSup U (s.val 0)))

private def restrictCochainsToUnion (n : ℕ) :
    (actualFiniteOrderedCechComplex F U).X n ≃ₗ[R]
      (actualFiniteOrderedCechComplex (G F U) (W U)).X n where
  toFun a s := componentRestrict F (jointOpen_preimage_image U s).le (a s)
  invFun a s := componentRestrict F (jointOpen_preimage_image U s).ge (a s)
  left_inv a := by
    funext s
    change componentRestrict F (jointOpen_preimage_image U s).ge
      (componentRestrict F (jointOpen_preimage_image U s).le (a s)) = a s
    rw [componentRestrict_trans, componentRestrict_refl]
  right_inv a := by
    funext s
    change componentRestrict F (jointOpen_preimage_image U s).le
      (componentRestrict F (jointOpen_preimage_image U s).ge (a s)) = a s
    rw [componentRestrict_trans, componentRestrict_refl]
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

set_option maxHeartbeats 1250000 in
-- This compares the actual section-module restrictions on the two presentations of each open.
private theorem restrictCochainsToUnion_d (n : ℕ)
    (a : (actualFiniteOrderedCechComplex F U).X n) :
    restrictCochainsToUnion F U (n + 1) (D F U n a) =
      D (G F U) (W U) n (restrictCochainsToUnion F U n a) := by
  funext s
  change componentRestrict F (jointOpen_preimage_image U s).le (D F U n a s) = _
  simp only [D, actualFiniteOrderedCechComplex_d_apply]
  simp only [map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro i _
  have hU : jointOpen U s ≤ jointOpen U (face i s) :=
    le_iInf fun k => iInf_le _ (i.succAbove k)
  have hW : jointOpen (W U) s ≤ jointOpen (W U) (face i s) :=
    le_iInf fun k => iInf_le _ (i.succAbove k)
  have hMap : ((G F U).obj.map (homOfLE hW).op).hom
      ((restrictCochainsToUnion F U n a) (face i s)) =
      componentRestrict F (Scheme.Hom.image_mono (j U) hW)
        (componentRestrict F (jointOpen_preimage_image U (face i s)).le (a (face i s))) :=
    rfl
  change ((-1 : ℤ) ^ i.val) •
      componentRestrict F (jointOpen_preimage_image U s).le
        (componentRestrict F hU (a (face i s))) =
    ((-1 : ℤ) ^ i.val) •
      ((G F U).obj.map (homOfLE hW).op).hom
        ((restrictCochainsToUnion F U n a) (face i s))
  rw [hMap, componentRestrict_trans, componentRestrict_trans]

set_option maxHeartbeats 1150000 in
-- The original terms restrict by isomorphisms on the same opens and intersections.
/-- Exactness on the union, with the literal open restriction of the
original sheaf, gives exactness on the same original finite family. -/
theorem actualFiniteOrderedCechComplex_exact_of_unionRestriction (n : ℕ)
    (h : ExactAt (G F U) (W U) n) : ExactAt F U n := by
  intro z
  constructor
  · intro hz
    change D F U (n + 1) z = 0 at hz
    have hCycle : D (G F U) (W U) (n + 1) (restrictCochainsToUnion F U (n + 1) z) = 0 := by
      rw [← restrictCochainsToUnion_d, hz, map_zero]
    obtain ⟨b,hb⟩ := (h (restrictCochainsToUnion F U (n + 1) z)).mp hCycle
    change D (G F U) (W U) n b = restrictCochainsToUnion F U (n + 1) z at hb
    obtain ⟨a,ha⟩ := (restrictCochainsToUnion F U n).surjective b
    refine ⟨a, (restrictCochainsToUnion F U (n + 1)).injective ?_⟩
    change restrictCochainsToUnion F U (n + 1) (D F U n a) = _
    rw [restrictCochainsToUnion_d, ha, hb]
  · rintro ⟨a,rfl⟩
    exact orderedCech_d_sq F U n a

end OpenRestriction

end WP.AlgebraicGeometry.AffineH1
