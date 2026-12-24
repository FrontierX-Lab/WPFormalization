import Papers.WP.Proof.Tight.JointCuspMask
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel

/-! Read both the lower bound and the tight-region test on the axis
catalogue of any specified representative of a physical moduli point. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspAxisTest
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
open Protected CuspDefect CuspShore
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

open PrunedWeights WP.V5.Local.BorderedWP WP.V5.CutComponentFamily

variable {R : CofiniteSurfaceGroup} {n g p k : ℕ}

section Test

variable {P : PeripheralSystem R.val n} {A : Fin n → ℝ}

def cycle (P : PeripheralSystem R.val n) (x : ActualSimpleOriginalCurve R.val) : Cycle P :=
  ⟨referenceUnorientedWord x.val.deck, Or.inr ⟨x.val, rfl, x.property⟩⟩

lemma internal (P : PeripheralSystem R.val n) (x : ActualSimpleOriginalCurve R.val) :
    ¬ ∃ i, boundary P i = cycle P x := CuspBounds.interior x.val _ rfl

lemma represent (c : Cycle P) (hc : ¬ ∃ i, boundary P i = c) :
    ∃ x : ActualSimpleOriginalCurve R.val, cycle P x = c := by
  rcases c.property with ⟨i, hi⟩ | ⟨x, hx, hs⟩
  · exact (hc ⟨i, Subtype.ext hi⟩).elim
  · exact ⟨⟨x, hs⟩, Subtype.ext hx⟩

def len (ρ : MarkedRepresentation P A) (x : ActualSimpleOriginalCurve R.val) : ℝ :=
  physicalLength (ρ.val.hom x.val.deck)

lemma length_eq (ρ : MarkedRepresentation P A) (x : ActualSimpleOriginalCurve R.val) :
    cycleLength (toMarkedClass ρ) (cycle P x) = len ρ x := by
  rw [cycleLength_interior ρ _ (internal P x)]
  rfl

lemma positive (ρ : MarkedRepresentation P A) (x : ActualSimpleOriginalCurve R.val) :
    0 < len ρ x := by
  rw [← length_eq]
  exact cycleLength_interior_pos _ _ (internal P x)

def Tight (e : Fin (p + k) ≃ Fin n) (ρ : MarkedRepresentation P A) : Prop :=
  ∀ i : Fin p, ∀ x : ActualSimpleOriginalCurve R.val,
    word (CuspMask.rename P e) p x.val.deck =
      word (CuspMask.rename P e) p (P.generator (e (Fin.castAdd k i))) →
    A (e (Fin.castAdd k i)) < len ρ x

lemma necessary (e : Fin (p + k) ≃ Fin n) (ρ : MarkedRepresentation P A)
    (h : CuspMask.test e p (toMarkedClass ρ)) : Tight e ρ := by
  intro i x he
  by_contra! hn
  have hc := h (Fin.castAdd k i) ((positive ρ x).trans_le hn) (cycle P x) he
    ((length_eq ρ x).le.trans hn)
  exact internal P x ⟨_, hc.symm⟩

lemma sufficient (hs : Stable g p) (D : ReferencePants R P g)
    (e : Fin (p + k) ≃ Fin n) (ρ : MarkedRepresentation P A)
    (hz : ∀ j, A (e (Fin.natAdd p j)) = 0) (h : Tight e ρ) :
    CuspMask.test e p (toMarkedClass ρ) := by
  intro j
  induction j using Fin.addCases with
  | right j =>
    intro hj
    exact (hj.ne' (hz j)).elim
  | left i =>
    intro _ c he hl
    by_cases hc : ∃ u, boundary P u = c
    · obtain ⟨u, rfl⟩ := hc
      let U := CuspMask.rename P e
      have he' : CuspDefect.projection U p (boundary U (e.symm u)).val =
          CuspDefect.projection U p (boundary U (Fin.castAdd k i)).val := by
        change CuspDefect.projection U p (boundary P (e (e.symm u))).val = _
        rw [e.apply_symm_apply]
        exact he
      have hi := distinct_protected U (actualWPPeripheral g p hs)
        (reindexReferencePants P e D) (actualWPPants g p hs) i (e.symm u)
        ((projection_eq_capped U _ _).mp he')
      rw [← hi, e.apply_symm_apply]
    obtain ⟨x, rfl⟩ := represent c hc
    rw [length_eq] at hl
    exact ((h i x he).not_ge hl).elim

end Test

section Parent

local notation "nn" => p + (k + 1)

variable {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)

local notation "A₀" => Fin.append L (fun _ : Fin (k + 1) => (0 : ℝ))

def lower (t : ℝ) (x : MarkedClass P (A₀)) : Prop :=
  ∀ i : Fin p, ∀ c : Cycle P, (¬ ∃ j, boundary P j = c) →
    CuspDefect.projection P p c.val =
      CuspDefect.projection P p (boundary P (Fin.castAdd (k + 1) i)).val →
    cycleLength x c ≤ L i → t ≤ cycleLength x c

lemma transport (t : ℝ) (x y : MarkedClass P (A₀))
    (h : forgetMarking P (A₀) x = forgetMarking P (A₀) y)
    (hx : lower L t x) : lower L t y := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  obtain ⟨τ, rfl⟩ := Quot.exists_rep y
  obtain ⟨a, ha, z, hz⟩ := (bordered_toModuli_eq_iff_markingOrbit P (A₀) ρ τ).mp h
  obtain ⟨F, hF, hE⟩ := ha.2
  let r : PeripheralRelabelling P 1 :=
    { deck := a
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hk : toMarkedClass (r.move P (A₀) ρ) = toMarkedClass τ := Quot.sound ⟨z, hz⟩
  change lower L t (toMarkedClass τ)
  rw [← hk]
  intro i c hc he hl
  rw [CuspTransfer.length] at hl ⊢
  have h' := CuspMask.forward r (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) p c
    (boundary P (Fin.castAdd (k + 1) i)) he
  rw [CuspTransfer.move_peripheral] at h'
  exact hx i _ (CuspTransfer.interior r c hc) h' hl

def Minimum (t : ℝ) (ρ : MarkedRepresentation P (A₀)) : Prop :=
  good (p + 1) (toMarkedClass ρ) ∧
    ∀ i : Fin p, ∀ x : ActualSimpleOriginalCurve R.val,
      word P p x.val.deck = word P p (P.generator (Fin.castAdd (k + 1) i)) →
      len ρ x ≤ L i → t ≤ len ρ x

lemma minimum_iff (t : ℝ) (ρ : MarkedRepresentation P (A₀)) :
    Minimum L t ρ ↔ good (p + 1) (toMarkedClass ρ) ∧ lower L t (toMarkedClass ρ) := by
  unfold Minimum
  refine and_congr_right' ⟨?_, ?_⟩
  · intro h i c hc he
    obtain ⟨x, rfl⟩ := represent c hc
    rw [length_eq]
    exact h i x he
  intro h i x he
  have hh := h i (cycle P x) (internal P x) he
  rwa [length_eq] at hh

variable (hs : Stable g p) (hL : ∀ i, 0 ≤ L i)
local notation "hg₀" => CuspCells.more_stable k hs
local notation "hA₀" => append_nonneg L hL (k + 1)
local notation "S₀" => (W₀).typeData g nn hg₀
local notation "P₀" => (S₀).referencePeripheral

set_option maxHeartbeats 1300000 in
-- Compare the supplied representative with the measurable marking of the same WP point.
theorem read (t : ℝ) (ρ : MarkedRepresentation (P₀) (A₀)) :
    CuspShortest.Least hs L t
      ((actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀).symm (toModuli ρ)) ↔
    Minimum L t ρ := by
  let S := actualWPStableModuliEquiv g nn (A₀) hg₀ hA₀
  let X := S.symm (toModuli ρ)
  let y := marking g nn (A₀) X
  have hh : forgetMarking (P₀) (A₀) y = S X :=
    (exists_marking g nn hg₀ (A₀) hA₀).choose_spec.2 X
  have hy : forgetMarking (P₀) (A₀) y = forgetMarking (P₀) (A₀) (toMarkedClass ρ) :=
    hh.trans (S.apply_symm_apply _)
  rw [← CuspShortest.floor_iff, minimum_iff]
  exact and_congr (CuspMask.read_good hg₀ (A₀) hA₀ _ (toMarkedClass ρ))
    ⟨transport L t _ _ hy, transport L t _ _ hy.symm⟩

end Parent
end WP.V5.GenuineChildCut.CuspAxisTest
end
