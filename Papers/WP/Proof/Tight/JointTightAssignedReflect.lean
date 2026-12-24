import Papers.WP.Proof.Tight.JointTightAssignedPeel
import Papers.WP.Proof.Tight.JointTightAssignedLive
import Papers.WP.Proof.Tight.JointTightAssignedForward

/-! A simple competitor carried by a child chamber and capped into a retained
class in the parent must be capped to an incident flag in that chamber. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedReflect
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding


open TightAssigned CuspCarry PantsHolonomy WP.V5.CutComponentFamily

variable {p n k : ℕ} {R : CofiniteSurfaceGroup}
    (D : MulticurveCutData p k) (a : Fin n → Fin D.components)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))

open TightAssignedLive TightAssignedApart PantsVertex

def name (P : PeripheralSystem R.val (p + n)) (u : Fin k → PSLAxis R.val) :
    Fin p ⊕ Fin k → Deck R.val :=
  Sum.elim (fun i => P.generator (i.castAdd n)) (fun i => (u i).deck)

theorem test (c : Fin D.components) {V : CofiniteSurfaceGroup}
    (Q : PeripheralSystem V.val ((TightAssigned.extend D a).boundaryCount c))
    (T : ReferencePants V Q (D.genus c)) (h : Stable (D.genus c) (D.boundaryCount c))
    (x : ActualSimpleOriginalCurve V.val)
    (hd : ∀ r : D.Boundary c,
      word (CuspMask.rename Q (order D a c)) (D.boundaryCount c) x.val.deck ≠
      word (CuspMask.rename Q (order D a c)) (D.boundaryCount c)
        (Q.generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r)))) :
    ∃ q : Prop, ∃ φ : Deck V.val →* D3,
      (∀ i : (TightAssigned.extend D a).Boundary c,
        IsConj (φ (Q.generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) i)))
          (code (pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) c i))) ∧
      (φ x.val.deck = 1 ↔ ¬q) := by
  let U := CuspMask.rename Q (order D a c)
  let M := D.boundaryCount c
  let N := D.assignedCount a c
  let e := Fintype.equivFin ((TightAssigned.extend D a).Boundary c)
  let T' := reindexReferencePants Q (order D a c) T
  have hw :
      ∃ q : Prop, ∃ φ : Deck V.val →* D3,
        (∀ i, IsConj (φ (U.generator i)) (code (q ∨ M ≤ i.val))) ∧
        (φ x.val.deck = 1 ↔ ¬ q) := by
    by_cases hn : word U M x.val.deck = word U M 1
    · obtain ⟨φ,hφ⟩ := TightAssignedInk.ink U T' h (fun i => False ∨ M ≤ i.val)
        (fun _ hi => Or.inr hi) (fun i _ hi _ => (hi.resolve_right i.isLt.not_ge).elim)
      have hz : Subgroup.normalClosure (CuspDefect.freeSet U M) ≤ φ.ker := by
        apply Subgroup.normalClosure_le_normal
        rintro _ ⟨i,hi,rfl⟩
        exact (CuspPaint.detects (hφ i)).mpr (Or.inr hi)
      exact ⟨False, φ, hφ, iff_of_true (hz ((word_one _ _ _).mp hn)) not_false⟩
    refine TightAssignedPeel.distinguish U M T' x hn ?_ ?_
    · intro i hi
      induction i using Fin.addCases with
      | left i => exact TightAssignedInk.survives U T' h i
      | right i => simp [M] at hi
    intro i hi
    induction i using Fin.addCases with
    | left i =>
      change word U M x.val.deck ≠ word U M (Q.generator (order D a c (i.castAdd N)))
      rw [order_first]
      exact hd _
    | right i => simp [M] at hi
  obtain ⟨q, φ, hφ, hx⟩ := hw
  refine ⟨q, φ, fun i => ?_, hx⟩
  have hp (j : Fin (M + N)) :
      (q ∨ M ≤ j.val) = pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) c
        (e.symm (order D a c j)) := by
    induction j using Fin.addCases with
    | left j =>
      unfold e
      rw [order_first, Equiv.symm_apply_apply]
      generalize (Fintype.equivFin (D.Boundary c)).symm j = r
      cases r with
      | inl b => simp [pattern, embed, b.val.isLt.not_ge, j.isLt.not_ge]
      | inr b => simp [pattern, embed, j.isLt.not_ge]
    | right j =>
      unfold e
      rw [order_last, Equiv.symm_apply_apply]
      simp [pattern, TightAssigned.join]
  have hh := hφ ((order D a c).symm (e i))
  change IsConj (φ (Q.generator (order D a c ((order D a c).symm (e i))))) _ at hh
  rw [hp, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hh
  exact hh

variable {P : PeripheralSystem R.val (p + n)} (u : Fin k → PSLAxis R.val)
    {S : Fin D.components → CofiniteSurfaceGroup}
    (Q : ∀ c, PeripheralSystem (S c).val ((TightAssigned.extend D a).boundaryCount c))
    (T : ∀ c, ReferencePants (S c) (Q c) (D.genus c))
    (j : ∀ c, Deck (S c).val →* Deck R.val)
    (hSide : ∀ c, CuspTag.Side P u (TightAssigned.extend D a) c (Q c) (j c))
    (he : Extend (TightAssigned.extend D a) S Q j)

include hs T in
theorem supply (q : Prop) (c : Fin D.components) :
    ∃ φ : Deck (S c).val →* D3, ∀ i : (TightAssigned.extend D a).Boundary c,
      IsConj (φ ((Q c).generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) i)))
        (code (pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) c i)) := by
  by_cases hq : q
  · refine ⟨1, fun i => ?_⟩
    have hi : pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) c i := by
      cases i with
      | inl i => exact Or.inl hq
      | inr i => exact hq
    rw [code_true hi]
    exact IsConj.refl _
  apply ink D a hs _ _ (fun _ hi => Or.inr hi) c (Q c) (T c)
  rintro (i|i) _ hi _
  · exact (hq (Or.resolve_right hi i.val.isLt.not_ge)).elim
  exact (hq hi).elim

include hs T he hSide in
theorem unique : Injective (fun z => word P p (name P u z)) := by
  rintro (i|i) (r|r) h
  · let b := fun i' : Fin (p + n) => i' = i.castAdd n ∨ p ≤ i'.val
    obtain ⟨F,hF,_⟩ := tint D a hs u Q T j hSide he b (fun _ hv => Or.inr hv) (by
      intro x y hx hy
      have h₁ := Or.resolve_right hx x.isLt.not_ge
      have h₂ := Or.resolve_right hy y.isLt.not_ge
      exact Fin.ext (congrArg (fun b : Fin (p + n) => b.val) (h₁.trans h₂.symm)))
    have h₁ := (kernel_iff P _ _ h F (fun a ha => (hF a).mpr (Or.inr ha))).mp
      ((hF _).mpr (Or.inl rfl))
    have h₂ := Or.resolve_right ((hF _).mp h₁) r.isLt.not_ge
    exact congrArg Sum.inl (Fin.ext (congrArg (fun a : Fin (p + n) => a.val) h₂.symm))
  · exact (distinct D a hs u Q T j hSide he r i h.symm).elim
  · exact (distinct D a hs u Q T j hSide he i r h).elim
  exact congrArg Sum.inr (seams D a hs u Q T j hSide he h)

include hs T he hSide in
theorem incident (c : Fin D.components) (x : ActualSimpleOriginalCurve (S c).val)
    (z : Fin p ⊕ Fin k) (hz : word P p (j c x.val.deck) = word P p (name P u z)) :
    ∃ r : D.Boundary c,
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c) x.val.deck =
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c)
        ((Q c).generator
          (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r))) := by
  by_contra! hn
  obtain ⟨q, φ, hφ, hx⟩ := test D a c (Q c) (T c) (hs c) x hn
  choose ψ hψ using supply D a hs Q T q
  let W := Function.update ψ c φ
  have hw (t) (i : (TightAssigned.extend D a).Boundary t) :
      IsConj (W t ((Q t).generator
        (Fintype.equivFin ((TightAssigned.extend D a).Boundary t) i)))
        (code (pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) t i)) := by
    by_cases h : t = c
    · subst t
      rw [show W c = φ from Function.update_self ..]
      exact hφ i
    rw [show W t = ψ t from Function.update_of_ne h ..]
    exact hψ t i
  obtain ⟨F, hF, hu, hW⟩ := glue D a _ _ u Q j hSide he W hw
  have h : F (name P u z) = 1 ↔ q := by
    cases z with
    | inl i =>
      exact (hF (i.castAdd n)).trans (or_iff_left i.isLt.not_ge)
    | inr i => exact hu i
  have h₀ := kernel_iff P _ _ hz F (fun i hi => (hF i).mpr (Or.inr hi))
  rw [hW, show W c = φ from Function.update_self .., hx, h] at h₀
  exact not_iff_self h₀

include hs T he hSide in
theorem reflect (c : Fin D.components) (x : ActualSimpleOriginalCurve (S c).val)
    (z : Fin p ⊕ Fin k) (hz : word P p (j c x.val.deck) = word P p (name P u z)) :
    ∃ r : D.Boundary c, index D c r = z ∧
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c) x.val.deck =
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c)
        ((Q c).generator
          (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r))) := by
  obtain ⟨r,h⟩ := incident D a hs u Q T j hSide he c x z hz
  refine ⟨r, unique D a hs u Q T j hSide he ?_, h⟩
  let t := Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r)
  have hw : word P p (j c x.val.deck) = word P p (j c ((Q c).generator t)) :=
    CuspTransfer.descend (j c) (D.boundaryCount c) p
      (TightAssignedForward.free D a u c (Q c) (j c) (hSide c))
      (a := referenceUnorientedWord x.val.deck)
      (b := referenceUnorientedWord ((Q c).generator t)) h
  refine Eq.trans (b := word P p (j c ((Q c).generator t))) ?_ (hw.symm.trans hz)
  apply Quot.sound
  left
  unfold t
  cases r with
  | inl r =>
    exact (hSide c).1 ⟨r.val.castAdd n, by simpa [TightAssigned.extend] using r.property⟩
  | inr r => exact (hSide c).2.1 r

variable {L : Fin p → ℝ} {K : Fin n → ℝ}
    (hReady : Ready u (TightAssigned.extend D a) S Q j)

theorem cube_conj (b v : D3) : (b * v * b⁻¹)^3 = b * v ^ 3 * b⁻¹ :=
  (map_pow (MulAut.conj b) v 3).symm

theorem cube {v : D3} {d : Prop} (h : IsConj v (code d)) : v ^ 3 = 1 := by
  have hh : code d ^ 3 = 1 := by
    by_cases hd : d
    · rw [code_true hd, one_pow]
    rw [code_false hd]
    decide
  obtain ⟨b,hb⟩ := isConj_iff.mp h.symm
  rw [← hb, cube_conj,
    hh, mul_one, mul_inv_cancel]

theorem raised {v : D3} (hv : v ^ 3 = 1) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) :
    v ^ m = 1 ↔ v = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, one_zpow]⟩
  by_contra hn
  have ht := orderOf_dvd_iff_zpow_eq_one.mpr h
  rw [orderOf_eq_prime hv hn] at ht
  exact hm ht

include hSide in
theorem order_three (b : Fin (p + n) → Prop) (d : Fin k → Prop)
    (φ : ∀ c, Deck (S c).val →* D3)
    (hφ : ∀ c (s : (TightAssigned.extend D a).Boundary c),
      IsConj (φ c ((Q c).generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) s)))
        (code (pattern D a b d c s)))
    (F : Deck R.val →* D3) (hF : ∀ c y, F (j c y) = 1 ↔ φ c y = 1)
    (i : Fin k) : F (u i).deck ^ 3 = 1 := by
  let c := D.edgeVertex (i, 0)
  let t : {z // (TightAssigned.extend D a).edgeVertex z = c} := ⟨(i, 0), rfl⟩
  let v := (Q c).generator (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (.inr t))
  have h₀ : F (j c v) ^ 3 = 1 := by
    rw [← map_pow, ← map_pow, hF, map_pow]
    exact cube (hφ c (.inr t))
  have hh : pslConjugateOrInverse (j c v) (u i).deck :=
    pslConjugateOrInverse_equivalence.symm ((hSide c).2.1 t)
  obtain ⟨g,hg | hg⟩ := hh
  · rw [hg, map_mul, map_mul, map_inv,
      cube_conj,
      h₀, mul_one, mul_inv_cancel]
  rw [hg, map_mul, map_mul, map_inv, map_inv,
    cube_conj, inv_pow,
    h₀, inv_one, mul_one, mul_inv_cancel]

include hs T he hSide in
theorem peripheral (r : Fin (p + n)) (i : Fin k) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m) :
    word P p (P.generator r) ≠ word P p ((u i).deck ^ m) := by
  intro h
  let b := fun x : Fin (p + n) => x = r ∨ p ≤ x.val
  let d := fun _ : Fin k => False
  have hh (c) : Sparse D a b d c := by
    rintro (x|x) (y|y) hx hy
    · have hx' : x.val.castAdd n = r := Or.resolve_right hx x.val.isLt.not_ge
      have hy' : y.val.castAdd n = r := Or.resolve_right hy y.val.isLt.not_ge
      exact congrArg Sum.inl (Subtype.ext (Fin.ext
        (congrArg (fun b : Fin (p + n) => b.val) (hx'.trans hy'.symm))))
    · exact False.elim hy
    · exact False.elim hx
    exact False.elim hx
  choose φ hφ using fun c => ink D a hs b d (fun _ hz => Or.inr hz) c (Q c) (T c) (hh c)
  obtain ⟨F,hF,hG,hW⟩ := glue D a b d u Q j hSide he φ hφ
  have hz := (kernel_iff P _ _ h F (fun a h => (hF a).mpr (Or.inr h))).mp
    ((hF r).mpr (Or.inl rfl))
  rw [map_zpow, raised (order_three D a u Q j hSide b d φ hφ F hW i) m hm] at hz
  exact (hG i).mp hz

include hs T he hSide in
theorem seamIndex (i l : Fin k) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (h : word P p ((u i).deck ^ m) = word P p (u l).deck) : i = l := by
  by_cases hi : D.edgeVertex (i, 0) = D.edgeVertex (i, 1)
  · choose φ hφ using fun c => loop_code D a c (Q c) (T c) i hi
    obtain ⟨F,hF,hG,hW⟩ := glue D a (fun _ => True) (fun e => e ≠ i) u Q j hSide he φ hφ
    have hh := kernel_iff P _ _ h F (fun r _ => (hF r).mpr trivial)
    by_contra hn
    have hz := hh.mpr ((hG l).mpr (Ne.symm hn))
    rw [map_zpow, raised (order_three D a u Q j hSide _ _ φ hφ F hW i) m hm] at hz
    exact ((hG i).mp hz) rfl
  let b := fun z : Fin (p + n) => p ≤ z.val
  let d := fun z : Fin k => z = i
  have hh (c) : Sparse D a b d c := by
    rintro (x|⟨⟨x,r⟩,hx⟩) (y|⟨⟨y,s⟩,hy⟩) h₁ h₂
    · exact (x.val.isLt.not_ge h₁).elim
    · exact (x.val.isLt.not_ge h₁).elim
    · exact (y.val.isLt.not_ge h₂).elim
    change x = i at h₁
    change y = i at h₂
    subst x y
    have hrs : r = s := by
      fin_cases r <;> fin_cases s
      · rfl
      · exact (hi (hx.trans hy.symm)).elim
      · exact (hi (hy.trans hx.symm)).elim
      rfl
    subst s
    rfl
  choose φ hφ using fun c => ink D a hs b d (fun _ hz => hz) c (Q c) (T c) (hh c)
  obtain ⟨F,hF,hG,_⟩ := glue D a b d u Q j hSide he φ hφ
  have hz := kernel_iff P _ _ h F (fun r hr => (hF r).mpr hr)
  exact ((hG l).mp (hz.mp (by rw [map_zpow, (hG i).mpr rfl, one_zpow]))).symm

include hs T he hSide in
theorem power_incident (c : Fin D.components) (x : ActualSimpleOriginalCurve (S c).val)
    (i : Fin k) (m : ℤ) (hm : ¬ (3 : ℤ) ∣ m)
    (hz : word P p (j c x.val.deck) = word P p ((u i).deck ^ m)) :
    ∃ r : D.Boundary c,
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c) x.val.deck =
      word (CuspMask.rename (Q c) (order D a c)) (D.boundaryCount c)
        ((Q c).generator
          (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r))) := by
  by_contra! hn
  obtain ⟨q, φ, hφ, hx⟩ := test D a c (Q c) (T c) (hs c) x hn
  choose ψ hψ using supply D a hs Q T q
  let W := Function.update ψ c φ
  have hw (t) (i : (TightAssigned.extend D a).Boundary t) :
      IsConj (W t ((Q t).generator
        (Fintype.equivFin ((TightAssigned.extend D a).Boundary t) i)))
        (code (pattern D a (fun b => q ∨ p ≤ b.val) (fun _ => q) t i)) := by
    by_cases h : t = c
    · subst t
      rw [show W c = φ from Function.update_self ..]
      exact hφ i
    rw [show W t = ψ t from Function.update_of_ne h ..]
    exact hψ t i
  obtain ⟨F, hF, hu, hW⟩ := glue D a _ _ u Q j hSide he W hw
  have h₀ := kernel_iff P _ _ hz F (fun i hi => (hF i).mpr (Or.inr hi))
  rw [hW, show W c = φ from Function.update_self .., hx, map_zpow,
    raised (order_three D a u Q j hSide _ _ W hw F hW i) m hm, hu] at h₀
  exact not_iff_self h₀

include hs T hReady hSide in
theorem power (y : ActualSimpleOriginalCurve R.val) (i : Fin k) (m : ℤ)
    (hm : ¬ (3 : ℤ) ∣ m)
    (hdis : ∀ i, Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val))
    (hz : word P p y.val.deck = word P p ((u i).deck ^ m)) :
    word P p y.val.deck = word P p (u i).deck := by
  obtain ⟨c, x, hx⟩ := hReady.1 y hdis
  have hy : word P p y.val.deck = word P p (j c x.val.deck) := Quot.sound (Or.inl hx)
  obtain ⟨r,h⟩ := power_incident D a hs u Q T j hSide hReady.2 c x i m hm (hy.symm.trans hz)
  let t := Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r)
  have hw : word P p (j c x.val.deck) = word P p (j c ((Q c).generator t)) :=
    CuspTransfer.descend (j c) (D.boundaryCount c) p
      (TightAssignedForward.free D a u c (Q c) (j c) (hSide c))
      (a := referenceUnorientedWord x.val.deck)
      (b := referenceUnorientedWord ((Q c).generator t)) h
  have hp : word P p (name P u (index D c r)) = word P p (j c ((Q c).generator t)) := by
    apply Quot.sound
    left
    unfold t
    cases r with
    | inl r =>
      exact (hSide c).1 ⟨r.val.castAdd n, by simpa [TightAssigned.extend] using r.property⟩
    | inr r => exact (hSide c).2.1 r
  have hname := (hy.trans hw).trans hp.symm
  have hpow := hz.symm.trans hname
  generalize index D c r = z at hpow hname
  cases z with
  | inl r =>
    exact (peripheral D a hs u Q T j hSide hReady.2 (r.castAdd n) i m hm hpow.symm).elim
  | inr r =>
    have hri := seamIndex D a hs u Q T j hSide hReady.2 i r m hm hpow
    subst r
    exact hname

include hs T hReady hSide in
theorem strict (x : PositiveLengths k) (ρ : MarkedRepresentation P (Fin.append L K))
    (τ : ∀ c, MarkedRepresentation (Q c) (TightAssignedMass.inherited D a L K x c))
    (hτ : ∀ c, (τ c).val = restrictMarkedHolonomy (j c) ρ.val)
    (ht : ∀ c, TightCutKernel.test (order D a c) (D.boundaryCount c) (toMarkedClass (τ c)))
    (y : ActualSimpleOriginalCurve R.val) (z : Fin p ⊕ Fin k)
    (hdis : ∀ i, Disjoint (pslAxisTrace R.val (u i)) (pslAxisTrace R.val y.val))
    (hz : word P p y.val.deck = word P p (name P u z)) :
    Sum.elim L x.val z < CuspAxisTest.len ρ y := by
  obtain ⟨c, v, hv⟩ := hReady.1 y hdis
  have hlen : len ρ y = len (τ c) v := by
    unfold len
    rw [hτ]
    change physicalLength (ρ.val.hom y.val.deck) = physicalLength (ρ.val.hom (j c v.val.deck))
    obtain ⟨b, hb|hb⟩ := hv
    · rw [hb, map_mul, map_mul, map_inv, physicalLength_conjugate]
    rw [hb, map_mul, map_mul, map_inv, map_inv, physicalLength_conjugate, physicalLength_inv]
  have hw : word P p y.val.deck = word P p (j c v.val.deck) := Quot.sound (Or.inl hv)
  obtain ⟨r, rfl, hr⟩ := reflect D a hs u Q T j hSide hReady.2 c v z (hw.symm.trans hz)
  have hl := (TightAssignedForward.criterion (hs c) (T c) _ _).mp (ht c)
    (Fintype.equivFin (D.Boundary c) r) v
  rw [order_first, Equiv.symm_apply_apply] at hl
  have hval : TightAssignedMass.inherited D a L K x c
      (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r)) =
      Sum.elim L x.val (index D c r) := by
    change inheritedCutLengths (TightAssigned.extend D a) c (Fin.append L K) x.val
      (Fintype.equivFin ((TightAssigned.extend D a).Boundary c) (embed D a c r)) = _
    rw [inheritedCutLengths, Equiv.symm_apply_apply]
    cases r with
    | inl r => exact Fin.append_left L K r.val
    | inr r => rfl
  rw [hlen, ← hval]
  exact hl hr

end WP.V5.GenuineChildCut.TightAssignedReflect
end
