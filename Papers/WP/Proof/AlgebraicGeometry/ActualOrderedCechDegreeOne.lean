import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteOrderedCechComplex
import Papers.WP.Proof.AlgebraicGeometry.FiniteOpenCoverCechLinearCohomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Native first sheaf cohomology controls the degree-one obstruction of
an actual strictly ordered finite Čech complex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.AffineH1

private theorem triangle_of_ordered {J A : Type} [LinearOrder J] [AddCommGroup A]
    (a : J → J → A) (hd : ∀ i, a i i = 0) (ha : ∀ i j, a j i = -a i j)
    (h : ∀ i j k, i < j → j < k → a i j + a j k = a i k) (i j k : J) :
    a i j + a j k = a i k := by
  by_cases hij : i = j
  · subst j
    rw [hd, zero_add]
  by_cases hjk : j = k
  · subst k
    rw [hd, add_zero]
  by_cases hik : i = k
  · subst k
    rw [ha i j, hd, add_neg_cancel]
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact h i j k h₁ h₂
    · rcases lt_or_gt_of_ne hik with h₃ | h₃
      · rw [ha k j, ← h i k j h₃ h₂]
        abel
      · rw [ha k j, ha k i, ← h k i j h₃ h₁]
        abel
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · rcases lt_or_gt_of_ne hik with h₃ | h₃
      · rw [ha j i, ← h j i k h₁ h₃]
        abel
      · rw [ha j i, ha k i, ← h j k i h₂ h₃]
        abel
    · rw [ha j i, ha k j, ha k i, ← h k j i h₂ h₁]
      abel

private theorem alternatingSumTwo {A : Type} [AddCommGroup A] (v : Fin 2 → A) :
    (∑ t : Fin 2, (-1 : ℤ) ^ t.val • v t) = v 0 - v 1 := by
  simp [Fin.sum_univ_two, sub_eq_add_neg]

private theorem alternatingSumThree {A : Type} [AddCommGroup A] (v : Fin 3 → A) :
    (∑ t : Fin 3, (-1 : ℤ) ^ t.val • v t) = v 0 - v 1 + v 2 := by
  rw [Fin.sum_univ_three]
  norm_num [sub_eq_add_neg]

section Topological

variable {R : Type} [CommRing R] {X : TopCat.{0}} (F : TopCat.Sheaf (ModuleCat.{0} R) X)
  {m : ℕ} (U : Fin m → Opens X)

private abbrev A := (forgetCoefficients (J := Opens.grothendieckTopology X)).obj F
private abbrev C := actualFiniteOrderedCechComplex F U
private abbrev W {l : ℕ} (s : Fin l → Fin m) := ⨅ j, U (s j)

private abbrev Tuple (m l : ℕ) := {s : Fin l → Fin m // StrictMono s}

private def face (s : Tuple m 3) (a : Fin 3) : Tuple m 2 :=
  ⟨s.val ∘ a.succAbove, s.property.comp (Fin.strictMono_succAbove a)⟩

private theorem le_face (s : Tuple m 3) (a : Fin 3) : W U s.val ≤ W U (face s a).val :=
  le_iInf fun t => iInf_le _ (a.succAbove t)

private def faceSection (z : (C F U).X 1) (s : Tuple m 3) (a : Fin 3) :
    (A F).obj.obj (op (W U s.val)) :=
  abRes (A F) (le_face U s a) (z (face s a))

private theorem orderedCycle_sum (z : (C F U).X 1) (hz : (C F U).d 1 2 z = 0)
    (s : Tuple m 3) :
    faceSection F U z s 0 - faceSection F U z s 1 + faceSection F U z s 2 = 0 := by
  have hd := actualFiniteOrderedCechComplex_d_apply F U 1 z s
  have he : (C F U).d 1 2 z s = 0 := congrArg (fun x : (C F U).X 2 => x s) hz
  have ht : (C F U).d 1 2 z s = (∑ a : Fin 3, (-1 : ℤ) ^ a.val • faceSection F U z s a) := hd
  rw [alternatingSumThree] at ht
  exact ht.symm.trans he

private def pair (i j : Fin m) (h : i < j) : {s : Fin 2 → Fin m // StrictMono s} :=
  ⟨Fin.cases i (fun _ => j), by
    intro a b hab
    have ha : a = 0 := Fin.ext (by omega)
    have hb : b = 1 := Fin.ext (by omega)
    subst a
    subst b
    exact h⟩

private def triple (i j k : Fin m) (hij : i < j) (hjk : j < k) :
    {s : Fin 3 → Fin m // StrictMono s} :=
  ⟨Fin.cases i (Fin.cases j (fun _ => k)), by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro a
    fin_cases a
    · exact hij
    · exact hjk⟩

private theorem le_pair {i j : Fin m} (h : i < j) {T : Opens X}
    (hi : T ≤ U i) (hj : T ≤ U j) : T ≤ W U (pair i j h).val := by
  apply le_iInf
  intro t
  fin_cases t
  · exact hi
  · exact hj

private def positivePair (z : (C F U).X 1) {i j : Fin m} (h : i < j)
    {T : Opens X} (hi : T ≤ U i) (hj : T ≤ U j) : (A F).obj.obj (op T) :=
  abRes (A F) (le_pair U h hi hj) (z (pair i j h))

private def fullPair (z : (C F U).X 1) (i j : Fin m) :
    (A F).obj.obj (op (U i ⊓ U j)) :=
  if h : i < j then positivePair F U z h inf_le_left inf_le_right
  else if h : j < i then -positivePair F U z h inf_le_right inf_le_left else 0

private theorem fullPair_res_of_lt (z : (C F U).X 1) {i j : Fin m} (h : i < j)
    {T : Opens X} (hi : T ≤ U i) (hj : T ≤ U j) :
    abRes (A F) (le_inf hi hj) (fullPair F U z i j) = positivePair F U z h hi hj := by
  rw [fullPair, dite_eq_left h]
  exact abRes_abRes _ _ _ _

private theorem fullPair_res_of_gt (z : (C F U).X 1) {i j : Fin m} (h : j < i)
    {T : Opens X} (hi : T ≤ U i) (hj : T ≤ U j) :
    abRes (A F) (le_inf hi hj) (fullPair F U z i j) = -positivePair F U z h hj hi := by
  rw [fullPair, dite_eq_right h.not_gt, dite_eq_left h, map_neg]
  exact congrArg Neg.neg (abRes_abRes _ _ _ _)

private theorem fullPair_res_diag (z : (C F U).X 1) (i : Fin m)
    {T : Opens X} (hi : T ≤ U i) :
    abRes (A F) (le_inf hi hi) (fullPair F U z i i) = 0 := by
  rw [fullPair, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i), map_zero]

private theorem restrictPair_congr (z : (C F U).X 1)
    {s t : {s : Fin 2 → Fin m // StrictMono s}} (h : s = t) {T : Opens X}
    (hs : T ≤ W U s.val) (ht : T ≤ W U t.val) :
    abRes (A F) hs (z s) = abRes (A F) ht (z t) := by
  subst t
  rfl

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 520000 in
-- The actual face sections lie over the original dependent intersections.
private theorem positivePair_triangle (z : (C F U).X 1) (hz : (C F U).d 1 2 z = 0)
    {i j k : Fin m} (hij : i < j) (hjk : j < k) {T : Opens X}
    (hi : T ≤ U i) (hj : T ≤ U j) (hk : T ≤ U k) :
    positivePair F U z hij hi hj + positivePair F U z hjk hj hk =
      positivePair F U z (hij.trans hjk) hi hk := by
  let s := triple i j k hij hjk
  have hT : T ≤ W U s.val := by
    apply le_iInf
    intro l
    fin_cases l
    · exact hi
    · exact hj
    · exact hk
  have e₀ : face s 0 = pair j k hjk := by
    apply Subtype.ext
    funext t
    fin_cases t <;> rfl
  have e₁ : face s 1 = pair i k (hij.trans hjk) := by
    apply Subtype.ext
    funext t
    fin_cases t <;> rfl
  have e₂ : face s 2 = pair i j hij := by
    apply Subtype.ext
    funext t
    fin_cases t <;> rfl
  have hFace (a : Fin 3) {j l : Fin m} (hjl : j < l) (eq : face s a = pair j l hjl)
      (hj : T ≤ U j) (hl : T ≤ U l) :
      abRes (A F) hT (faceSection F U z s a) = positivePair F U z hjl hj hl := by
    exact (abRes_abRes (A F) _ _ _).trans
      (restrictPair_congr F U z eq _ (le_pair U hjl hj hl))
  have ht := (congrArg (abRes (A F) hT) (orderedCycle_sum F U z hz s)).trans (map_zero _)
  rw [map_add, map_sub, hFace 0 hjk e₀ hj hk, hFace 1 (hij.trans hjk) e₁ hi hk,
    hFace 2 hij e₂ hi hj] at ht
  apply sub_eq_zero.mp
  calc
    _ = _ := by abel
    _ = 0 := ht

end Topological

variable {R : Type} [CommRing R] {X : Scheme.{0}} (F : TopCat.Sheaf (ModuleCat.{0} R) X)
  {m : ℕ} (U : Fin m → X.Opens)

private theorem fullPair_cocycle (z : (C F U).X 1) (hz : (C F U).d 1 2 z = 0) :
    IsOpenCoverOneCocycle (A F) U (fullPair F U z) := by
  intro i j k T hi hj hk
  let J := {l : Fin m // T ≤ U l}
  let b (i j : J) := abRes (A F) (le_inf i.property j.property) (fullPair F U z i.val j.val)
  have hd (i : J) : b i i = 0 := fullPair_res_diag F U z i.val i.property
  have ha (i j : J) : b j i = -b i j := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (fullPair_res_of_gt F U z h j.property i.property).trans
        (congrArg Neg.neg (fullPair_res_of_lt F U z h i.property j.property)).symm
    · have he : i = j := Subtype.ext h
      subst j
      rw [hd, neg_zero]
    · rw [show b j i = positivePair F U z h j.property i.property from
          fullPair_res_of_lt F U z h j.property i.property,
        show b i j = -positivePair F U z h j.property i.property from
          fullPair_res_of_gt F U z h i.property j.property, neg_neg]
  have ht (i j k : J) (hij : i < j) (hjk : j < k) : b i j + b j k = b i k := by
    dsimp only [b]
    rw [fullPair_res_of_lt F U z hij, fullPair_res_of_lt F U z hjk,
      fullPair_res_of_lt F U z (hij.trans hjk)]
    exact positivePair_triangle F U z hz hij hjk i.property j.property k.property
  exact triangle_of_ordered b hd ha ht ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩

set_option maxHeartbeats 1000000 in
-- The abstract additive coboundary is read in the original typed degree-zero term.
/-- The genuine ordered Čech differential is exact at degree one when the
underlying actual additive sheaf has zero native first cohomology. -/
theorem actualFiniteOrderedCech_exact_one_of_nativeH1_zero [HasExt.{0} (AdditiveSheaves X)]
    (hU : iSup U = ⊤) (hZero : Subsingleton ((A F).H 1)) :
    Function.Exact (fun v : (C F U).X 0 => (C F U).d 0 1 v)
      (fun v : (C F U).X 1 => (C F U).d 1 2 v) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a,ha⟩ := exists_finiteOpenCech_difference_of_nativeH1_zero (A F) hZero U hU
      (fullPair F U z) (fullPair_cocycle F U z hz)
    let u : (C F U).X 0 := fun s => abRes (A F) (iInf_le (fun l => U (s.val l)) 0) (a (s.val 0))
    refine ⟨u,?_⟩
    funext s
    let i := s.val 0
    let j := s.val 1
    have hij : i < j := s.property (by decide)
    have hs : s = pair i j hij := by
      apply Subtype.ext
      funext t
      fin_cases t <;> rfl
    let T := W U s.val
    have hi : T ≤ U i := iInf_le (fun l => U (s.val l)) 0
    have hj : T ≤ U j := iInf_le (fun l => U (s.val l)) 1
    have h := (ha i j T hi hj).trans (fullPair_res_of_lt F U z hij hi hj)
    change (C F U).d 0 1 u s = z s
    rw [actualFiniteOrderedCechComplex_d_apply (X := (X : TopCat)) F U 0 u s, alternatingSumTwo]
    change abRes (A F) _ (abRes (A F) _ (a j)) - abRes (A F) _ (abRes (A F) _ (a i)) = z s
    rw [abRes_abRes, abRes_abRes, h]
    change abRes (A F) (le_pair U hij hi hj) (z (pair i j hij)) = z s
    refine (restrictPair_congr F U z hs.symm _ (le_refl T)).trans ?_
    have he : (homOfLE (le_refl T)).op = 𝟙 (op T) := Subsingleton.elim _ _
    exact (congrArg (fun f => (A F).obj.map f (z s)) he).trans
      (ConcreteCategory.congr_hom ((A F).obj.map_id (op T)) (z s))
  · rintro ⟨x,rfl⟩
    exact ConcreteCategory.congr_hom ((C F U).d_comp_d 0 1 2) x

private def orderedReadout (c : ∀ i j, F.obj.obj (op (U i ⊓ U j))) : (C F U).X 1 :=
  fun s => abRes (A F)
    (le_inf (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1))
    (c (s.val 0) (s.val 1))

private theorem positivePair_readout (c : ∀ i j, F.obj.obj (op (U i ⊓ U j)))
    {i j : Fin m} (h : i < j) {T : X.Opens} (hi : T ≤ U i) (hj : T ≤ U j) :
    positivePair F U (orderedReadout F U c) h hi hj = abRes (A F) (le_inf hi hj) (c i j) := by
  unfold positivePair orderedReadout
  rw [abRes_abRes]
  rfl

private theorem readout_cycle (c : openCoverOneCocycleSubmodule F U) :
    (C F U).d 1 2 (orderedReadout F U c.val) = 0 := by
  funext s
  rw [actualFiniteOrderedCechComplex_d_apply, alternatingSumThree]
  let V := W U s.val
  let i := s.val 0
  let j := s.val 1
  let k := s.val 2
  have hi : V ≤ U i := iInf_le _ 0
  have hj : V ≤ U j := iInf_le _ 1
  have hk : V ≤ U k := iInf_le _ 2
  have h₀ : faceSection F U (orderedReadout F U c.val) s 0 =
      abRes (A F) (le_inf hj hk) (c.val j k) := by
    unfold faceSection orderedReadout
    rw [abRes_abRes]
    rfl
  have h₁ : faceSection F U (orderedReadout F U c.val) s 1 =
      abRes (A F) (le_inf hi hk) (c.val i k) := by
    unfold faceSection orderedReadout
    rw [abRes_abRes]
    rfl
  have h₂ : faceSection F U (orderedReadout F U c.val) s 2 =
      abRes (A F) (le_inf hi hj) (c.val i j) := by
    unfold faceSection orderedReadout
    rw [abRes_abRes]
    rfl
  change faceSection F U (orderedReadout F U c.val) s 0 -
      faceSection F U (orderedReadout F U c.val) s 1 +
      faceSection F U (orderedReadout F U c.val) s 2 = 0
  rw [h₀, h₁, h₂, ← c.property i j k V hi hj hk]
  abel

private theorem fullPair_readout (c : openCoverOneCocycleSubmodule F U) (i j : Fin m) :
    fullPair F U (orderedReadout F U c.val) i j = c.val i j := by
  have hDiag (a : Fin m) {T : X.Opens} (ha : T ≤ U a) :
      abRes (A F) (le_inf ha ha) (c.val a a) = 0 := by
    have h := c.property a a a T ha ha ha
    apply add_left_cancel (a := abRes (A F) (le_inf ha ha) (c.val a a))
    simpa only [add_zero] using h
  rcases lt_trichotomy i j with h | rfl | h
  · rw [fullPair, dite_eq_left h, positivePair_readout]
    simp [abRes]
  · rw [fullPair, dite_eq_right (lt_irrefl i), dite_eq_right (lt_irrefl i)]
    simpa [abRes, eq_comm] using hDiag i (T := U i ⊓ U i) inf_le_left
  · rw [fullPair, dite_eq_right h.not_gt, dite_eq_left h, positivePair_readout]
    have h' := c.property j i j (U i ⊓ U j) inf_le_right inf_le_left inf_le_right
    rw [hDiag j inf_le_right] at h'
    let c₀ : (A F).obj.obj (op (U i ⊓ U j)) := c.val i j
    let c₁ := abRes (A F) (V := U i ⊓ U j) (le_inf inf_le_right inf_le_left) (c.val j i)
    have h'' : c₁ + c₀ = 0 := by
      simpa [c₁, c₀, abRes] using h'
    change -c₁ = c₀
    calc
      -c₁ = -c₁ + (c₁ + c₀) := by rw [h'', add_zero]
      _ = c₀ := by abel

private theorem readout_fullPair (z : (C F U).X 1) :
    orderedReadout F U (fullPair F U z) = z := by
  funext s
  let i := s.val 0
  let j := s.val 1
  have hij : i < j := s.property (by decide)
  have hs : s = pair i j hij := by
    apply Subtype.ext
    funext t
    fin_cases t <;> rfl
  let V := W U s.val
  have hi : V ≤ U i := iInf_le _ 0
  have hj : V ≤ U j := iInf_le _ 1
  change abRes (A F) (le_inf hi hj) (fullPair F U z i j) = z s
  rw [fullPair_res_of_lt F U z hij hi hj]
  unfold positivePair
  refine (restrictPair_congr F U z hs.symm _ (le_refl V)).trans ?_
  have hMap : (A F).obj.map (homOfLE (le_refl V)).op = 𝟙 _ := by
    rw [show (homOfLE (le_refl V)).op = 𝟙 (op V) from Subsingleton.elim _ _]
    exact (A F).obj.map_id _
  unfold abRes
  rw [hMap]
  rfl

set_option maxHeartbeats 950000 in
-- Each local restriction retains the original coefficient action.
/-- Full original degree-one cocycles and strictly ordered degree-one
cycles are linearly equivalent over the original coefficient ring. -/
def actualFiniteOrderedCechOneCyclesEquiv :
    openCoverOneCocycleSubmodule F U ≃ₗ[R] LinearMap.ker ((C F U).d 1 2).hom :=
  LinearEquiv.ofBijective
    { toFun := fun c => ⟨orderedReadout F U c.val, readout_cycle F U c⟩
      map_add' := by
        intro c d
        apply Subtype.ext
        funext s
        let r := (F.obj.map (homOfLE (le_inf
          (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1))).op).hom
        exact map_add r (c.val (s.val 0) (s.val 1)) (d.val (s.val 0) (s.val 1))
      map_smul' := by
        intro a c
        apply Subtype.ext
        funext s
        let r := (F.obj.map (homOfLE (le_inf
          (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1))).op).hom
        exact map_smul r a (c.val (s.val 0) (s.val 1)) }
    ⟨fun c d h => by
      apply Subtype.ext
      funext i j
      exact (fullPair_readout F U c i j).symm.trans
        ((congrArg (fun z => fullPair F U z.val i j) h).trans (fullPair_readout F U d i j)),
      fun z => ⟨⟨fullPair F U z.val, fullPair_cocycle F U z.val z.property⟩,
        Subtype.ext (readout_fullPair F U z.val)⟩⟩

private def zeroReadout (a : ∀ i, F.obj.obj (op (U i))) : (C F U).X 0 :=
  fun s => abRes (A F) (iInf_le (fun l => U (s.val l)) 0) (a (s.val 0))

private theorem zeroReadout_surjective : Function.Surjective (zeroReadout F U) := by
  intro x
  let singleton (i : Fin m) : Tuple m 1 := ⟨fun _ => i, by
    intro a b hab
    exact (lt_irrefl a (Subsingleton.elim a b ▸ hab)).elim⟩
  let a (i : Fin m) : F.obj.obj (op (U i)) :=
    abRes (A F) (le_iInf (fun _ => le_rfl)) (x (singleton i))
  refine ⟨a, ?_⟩
  funext s
  let i := s.val 0
  have hs : singleton i = s := by
    apply Subtype.ext
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  change abRes (A F) _ (abRes (A F) _ (x (singleton i))) = x s
  rw [abRes_abRes]
  have hCongr {t t' : Tuple m 1} (ht : t = t') {T : X.Opens}
      (ht₀ : T ≤ W U t.val) (ht₁ : T ≤ W U t'.val) :
      abRes (A F) ht₀ (x t) = abRes (A F) ht₁ (x t') := by
    subst t'
    rfl
  refine (hCongr hs _ (le_refl (W U s.val))).trans ?_
  have hMap : (A F).obj.map (homOfLE (le_refl (W U s.val))).op = 𝟙 _ := by
    rw [show (homOfLE (le_refl (W U s.val))).op = 𝟙 (op (W U s.val)) from
      Subsingleton.elim _ _]
    exact (A F).obj.map_id _
  unfold abRes
  rw [hMap]
  rfl

private theorem orderedReadout_boundary (a : ∀ i, F.obj.obj (op (U i))) :
    orderedReadout F U (openCoverZeroLinearDifferential F U a).val =
      -((C F U).d 0 1 (zeroReadout F U a)) := by
  funext s
  let i := s.val 0
  let j := s.val 1
  let V := W U s.val
  have hi : V ≤ U i := iInf_le _ 0
  have hj : V ≤ U j := iInf_le _ 1
  change abRes (A F) (le_inf hi hj)
      (abRes (A F) inf_le_left (a i) - abRes (A F) inf_le_right (a j)) =
    -((C F U).d 0 1 (zeroReadout F U a) s)
  rw [actualFiniteOrderedCechComplex_d_apply, alternatingSumTwo, map_sub,
    abRes_abRes, abRes_abRes]
  change abRes (A F) hi (a i) - abRes (A F) hj (a j) =
    -(abRes (A F) _ (abRes (A F) _ (a j)) - abRes (A F) _ (abRes (A F) _ (a i)))
  rw [abRes_abRes, abRes_abRes]
  abel

set_option maxHeartbeats 1100000 in
-- The full differential uses the opposite sign, which preserves the literal boundary image.
/-- The homology of the bounded strictly ordered complex agrees with the
full native Čech quotient of the same finite cover in degree one. -/
def actualFiniteOrderedCechHomologyOneEquivOpenCover :
    (C F U).homology 1 ≃ₗ[R] OpenCoverLinearCechH1 F U := by
  let S := (C F U).sc' 0 1 2
  let e : openCoverOneCocycleSubmodule F U ≃ₗ[R] LinearMap.ker S.g.hom :=
    actualFiniteOrderedCechOneCyclesEquiv F U
  let a := openCoverZeroLinearDifferential F U
  let b := S.moduleCatToCycles
  have he (x : ∀ i, F.obj.obj (op (U i))) : e (a x) = -(b (zeroReadout F U x)) :=
    Subtype.ext (orderedReadout_boundary F U x)
  have hr : (LinearMap.range a).map e.toLinearMap = LinearMap.range b := by
    ext y
    constructor
    · rintro ⟨x, ⟨w, rfl⟩, rfl⟩
      exact ⟨-(zeroReadout F U w), (map_neg b _).trans (he w).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨x, hx⟩ := zeroReadout_surjective F U w
      refine ⟨-(a x), ⟨-x, map_neg a x⟩, ?_⟩
      change e (-(a x)) = b w
      rw [map_neg, he, neg_neg, hx]
  exact ((C F U).homologyIsoSc' 0 1 2
      (ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
      (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl))).toLinearEquiv ≪≫ₗ
    S.moduleCatHomologyIso.toLinearEquiv ≪≫ₗ
      (Submodule.Quotient.equiv (LinearMap.range a) (LinearMap.range b) e hr).symm

/-- The value on an ordered pair is the original pair section restricted to its ordered open. -/
theorem actualFiniteOrderedCechOneCyclesEquiv_apply
    (z : openCoverOneCocycleSubmodule F U) (s : Tuple m 2) :
    (actualFiniteOrderedCechOneCyclesEquiv F U z).val s =
      (F.obj.map (homOfLE (le_inf
        (iInf_le (fun l => U (s.val l)) 0) (iInf_le (fun l => U (s.val l)) 1))).op)
        (z.val (s.val 0) (s.val 1)) := rfl

/-- Restricting a full cocycle to the ordered complex preserves the actual boundary image. -/
theorem actualFiniteOrderedCechOneCyclesEquiv_mem_boundary_iff
    (z : openCoverOneCocycleSubmodule F U) :
    (actualFiniteOrderedCechOneCyclesEquiv F U z).val ∈ LinearMap.range ((C F U).d 0 1).hom ↔
      z ∈ LinearMap.range (openCoverZeroLinearDifferential F U) := by
  let e := actualFiniteOrderedCechOneCyclesEquiv F U
  let a := openCoverZeroLinearDifferential F U
  let b := ((C F U).d 0 1).hom
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨x, hx⟩ := zeroReadout_surjective F U w
    have he : (e (a x)).val = -(b w) := by
      change orderedReadout F U (a x).val = -(b w)
      rw [orderedReadout_boundary, hx]
    refine ⟨-x, e.injective (Subtype.ext ?_)⟩
    calc
      (e (a (-x))).val = -(e (a x)).val := by rw [map_neg, map_neg]; rfl
      _ = (e z).val := (congrArg Neg.neg he).trans ((neg_neg _).trans hw)
  · rintro ⟨x, rfl⟩
    refine ⟨-(zeroReadout F U x), ?_⟩
    change b (-(zeroReadout F U x)) = orderedReadout F U (a x).val
    exact (map_neg b _).trans (orderedReadout_boundary F U x).symm

end WP.AlgebraicGeometry.AffineH1
