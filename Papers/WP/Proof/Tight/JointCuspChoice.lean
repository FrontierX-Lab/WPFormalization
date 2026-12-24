import Papers.WP.Proof.Tight.JointCuspMinimum
import Papers.WP.Proof.Tight.JointCuspSelector

/-! The shortest member of a genuine cuff orbit on the marked WP space.
The selector descends under the cuff stabilizer and gives precisely the
prescribed function after summing on the parent orbit. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspChoice

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP WP.External WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal WP.V5.Local.CutTree
open WP.V5.Stage1.DisjointCarriers WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n}
  {M : GeometricMarkingGroup P} {E : ReferencePants R P g} {L : Fin n → ℝ}
  (C : MeasurablePhysicalFNCoordinates E L) (B : BorderedWP.InversePrecompositionAction P L M)
  (i : Fin (pantsDimension g n))

local notation "X" => BorderedWP.MarkedClass P L
local notation "Y" => BorderedWP.Moduli P L
local notation "K" => MappingClass P M
local notation "H" => referenceOrderedTupleStabilizer M (fun _ : Fin 1 => (E.axis i).deck)
local notation "π" => BorderedWP.forgetMarking P L

def move (c : K ⧸ H) (x : X) := BorderedWP.move P L B c.out⁻¹ x

def radius (x : X) := (C.chart x).val.1 i

theorem finite (x : X) (A : ℝ) :
    Set.Finite {c : K ⧸ H | radius C i (move (E:=E) B i c x) ≤ A} := by
  obtain ⟨e, he⟩ := exists_singleton_coset_word_equiv M (E.axis i).deck
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep x
  have hx : BorderedWP.toMarkedClass ρ = x := hρ
  have hf := CuspMinimum.finite B ρ (E.axis i) A
  apply (hf.preimage e.injective.injOn).subset
  intro c hc
  change referenceWordLength ρ (e c).val ≤ A
  have h : referenceWordLength ρ (e c).val = radius C i (move (E:=E) B i c x) := by
    let _ := M.inner_normal
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective c.out
    have he' : mappingClassOf P M a = c.out := ha
    rw [he, ← hx, radius, move, ← he', ← map_inv, BorderedWP.move,
      B.on_representatives, C.actualLength]
    rfl
  exact h.trans_le hc

theorem forget_move (c : K ⧸ H) (x : X) : π (move (E:=E) B i c x) = π x :=
  ((B.orbit_fibres x (move (E:=E) B i c x)).mpr ⟨c.out⁻¹, rfl⟩).symm

variable (σ : BorderedWP.Moduli P L → BorderedWP.MarkedClass P L)
  (u : BorderedWP.Moduli P L → ℝ≥0∞)

def test (x : X) : ℝ≥0∞ :=
  CuspSelector.weight π σ (move (E:=E) B i) (radius C i) u x

lemma invariant (r : H) (x : X) :
    test C B i σ u (BorderedWP.move P L B r.val x) = test C B i σ u x :=
  CuspSelector.invariant π σ (move (E:=E) B i) (radius C i) u
    ((B.orbit_fibres x _).mpr ⟨r.val, rfl⟩).symm
    (positive_cuff_length_invariant C B i r x)

theorem total (hs : RightInverse σ π) (x : X) :
    (∑' c, test C B i σ u (move (E:=E) B i c x)) = u (π x) := by
  apply CuspSelector.normalized π σ (move (E:=E) B i) (radius C i) u x
    (fun c => forget_move (E:=E) B i c x) _ (finite C B i (σ (π x)))
  intro F
  exact (positive_orbit_test_as_coset_sum M C B i F x).symm.trans
    ((congrArg (referenceOrbitLengthTest M (E.axis i).deck F) (hs (π x)).symm).trans
      (positive_orbit_test_as_coset_sum M C B i F (σ (π x))))

variable {D : ReferencePants R P g} {F : BorderedWP.ClassicalFNCoordinates D L}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M B ν)

include O in
theorem measurable [Countable K] (hs : Measurable σ) (hu : Measurable u) :
    Measurable (test C B i σ u) := by
  let _ : Countable (K ⧸ H) := (QuotientGroup.mk_surjective (s := H)).countable
  apply CuspSelector.measurable π σ (move (E:=E) B i) (radius C i) u
    (BorderedWP.measurable_forgetMarking P L) hs _ _ hu
  · exact fun c => (O.marked_invariant c.out⁻¹).measurable
  · exact (measurable_pi_apply i).comp
      (measurable_fst.comp (measurable_subtype_coe.comp C.chart.measurable))

lemma orbit_sum (x y : X) (he : π x = π y) (f : ℝ → ℝ≥0∞) :
    (∑' c, f (radius C i (move (E:=E) B i c x))) = ∑' c, f (radius C i (move (E:=E) B i c y)) :=
  (positive_orbit_test_as_coset_sum M C B i f x).symm.trans
    ((congrArg (referenceOrbitLengthTest M (E.axis i).deck f) he).trans
      (positive_orbit_test_as_coset_sum M C B i f y))

lemma same_values (x y : X) (he : π x = π y) (c : K ⧸ H) :
    ∃ d, radius C i (move (E:=E) B i d y) = radius C i (move (E:=E) B i c x) := by
  classical
  let t := radius C i (move (E:=E) B i c x)
  let f := fun r : ℝ => if r = t then (1 : ℝ≥0∞) else 0
  by_contra! hn
  have hz : (∑' d, f (radius C i (move (E:=E) B i d y))) = 0 :=
    ENNReal.tsum_eq_zero.mpr fun d => ite_eq_right (hn d)
  rw [← orbit_sum C B i x y he] at hz
  exact one_ne_zero ((show f t = 1 by simp [f]).symm.trans (ENNReal.tsum_eq_zero.mp hz c))

lemma has_self (x : X) :
    ∃ c, radius C i (move (E:=E) B i c x) = radius C i x := by
  let c : K ⧸ H := QuotientGroup.mk 1
  have hc : c.out⁻¹ ∈ H := by
    have h : QuotientGroup.mk (s:=H) c.out = QuotientGroup.mk 1 := Quotient.out_eq c
    simpa using (QuotientGroup.eq.mp h)
  exact ⟨c, positive_cuff_length_invariant C B i ⟨c.out⁻¹, hc⟩ x⟩

def Minimal (x : X) : Prop :=
  ∀ c, radius C i x ≤ radius C i (move (E:=E) B i c x)

def Unique (x : X) : Prop :=
  ∃! c, radius C i (move (E:=E) B i c x) = radius C i x

lemma radius_nonneg (x : X) : 0 ≤ radius C i x := ((C.chart x).property i).le

lemma wins_iff (hs : RightInverse σ π) (x : X) :
    ENNReal.ofReal (radius C i x) = CuspSelector.best σ (move (E:=E) B i) (radius C i) (π x) ↔
      Minimal C B i x := by
  unfold CuspSelector.best
  constructor
  · intro h c
    obtain ⟨d, hd⟩ := same_values C B i x _ (hs (π x)).symm c
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.trans_le (iInf_le _ d))
    rw [hd, ENNReal.toReal_ofReal (radius_nonneg C i x)] at he
    exact he.trans_eq (ENNReal.toReal_ofReal (radius_nonneg C i (move (E:=E) B i c x)))
  intro h
  apply le_antisymm
  · refine le_iInf fun c => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨d, hd⟩ := same_values C B i _ x (hs (π x)) c
    exact (h d).trans_eq hd
  obtain ⟨c, hc⟩ := has_self C B i x
  obtain ⟨d, hd⟩ := same_values C B i x _ (hs (π x)).symm c
  exact (iInf_le _ d).trans_eq (congrArg ENNReal.ofReal (hd.trans hc))

lemma unit_count (hs : RightInverse σ π) (x : X)
    (h : Minimal C B i x) (h₁ : Unique C B i x) :
    CuspSelector.count σ (move (E:=E) B i) (radius C i) (π x) = 1 := by
  let f := CuspSelector.wins σ (move (E:=E) B i) (radius C i) (π x)
  have he := (wins_iff C B i σ hs x).mpr h
  change (∑' c, f (radius C i (move (E:=E) B i c (σ (π x))))) = _
  rw [orbit_sum C B i _ x (hs (π x))]
  obtain ⟨c, hc, hu⟩ := h₁
  rw [tsum_eq_single c, hc]
  · exact CuspSelector.wins_one _ _ _ he
  intro d hd
  apply CuspSelector.wins_zero
  intro h'
  apply hd
  apply hu
  have heq := congrArg ENNReal.toReal (h'.trans he.symm)
  rwa [ENNReal.toReal_ofReal (radius_nonneg C i (move (E:=E) B i d x)),
    ENNReal.toReal_ofReal (radius_nonneg C i x)] at heq

theorem indicator (hs : RightInverse σ π) (x : X) (S : Set Y)
    (h₁ : π x ∈ S → Minimal C B i x → Unique C B i x) :
    test C B i σ (S.indicator (fun _ => 1)) x =
      {y | π y ∈ S ∧ Minimal C B i y}.indicator (fun _ => 1) x := by
  by_cases hx : π x ∈ S
  · by_cases h : Minimal C B i x
    · have hW := CuspSelector.wins_one _ _ _ ((wins_iff C B i σ hs x).mpr h)
      simp [test, CuspSelector.weight, hx, h, unit_count C B i σ hs x h (h₁ hx h), hW]
    · have hW := CuspSelector.wins_zero _ _ _ ((wins_iff C B i σ hs x).not.mpr h)
      simp [test, CuspSelector.weight, hx, h, hW]
  · simp [test, CuspSelector.weight, hx]

end WP.V5.GenuineChildCut.CuspChoice
end
