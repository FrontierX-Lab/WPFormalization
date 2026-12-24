import Papers.WP.Proof.Tight.JointCuspRelabel
import Papers.WP.Proof.Tight.JointCuspTransfer

/-! The protected-region test in the original boundary order, on any marking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspMask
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

open PrunedWeights WP.V5.Local.BorderedWP

section Marked
variable {R : CofiniteSurfaceGroup} {n m g p k : ℕ} {P : PeripheralSystem R.val n}
  {f : Equiv.Perm (Fin n)} {A : Fin n → ℝ}

abbrev rename (P : PeripheralSystem R.val n) (e : Fin m ≃ Fin n) := reindexPeripheral P e

def test (e : Fin m ≃ Fin n) (p : ℕ) (x : MarkedClass P A) : Prop :=
  ∀ i, 0 < A (e i) → ∀ c : Cycle P,
    CuspDefect.projection (rename P e) p c.val =
      CuspDefect.projection (rename P e) p (boundary P (e i)).val →
    cycleLength x c ≤ A (e i) → c = boundary P (e i)

lemma normal (x : MarkedClass P A) (p : ℕ) :
    test (Equiv.refl (Fin n)) p x ↔ good p x := Iff.rfl

lemma forward (a : PeripheralRelabelling P f) (e d : Fin m ≃ Fin n)
    (he : ∀ i, f (e i) = d i) (p : ℕ) (c b : Cycle P)
    (h : CuspDefect.projection (rename P e) p c.val =
      CuspDefect.projection (rename P e) p b.val) :
    CuspDefect.projection (rename P d) p (CuspTransfer.move a c).val =
      CuspDefect.projection (rename P d) p (CuspTransfer.move a b).val := by
  refine CuspTransfer.descend a.deck.toMonoidHom p p ?_ h
  intro i hi
  have hw : word (rename P d) p (a.deck (P.generator (e i))) =
      word (rename P d) p (P.generator (d i)) := by
    rw [← he i]
    exact Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (a.peripheral (e i))))
  exact hw.trans ((word_one _ _ _).mpr
    (Subgroup.subset_normalClosure (show P.generator (d i) ∈ freeSet (rename P d) p from
      ⟨i, hi, rfl⟩)))

lemma cap (a : PeripheralRelabelling P f) (e d : Fin m ≃ Fin n)
    (he : ∀ i, f (e i) = d i) (p : ℕ) (c b : Cycle P) :
    CuspDefect.projection (rename P e) p c.val =
      CuspDefect.projection (rename P e) p b.val ↔
    CuspDefect.projection (rename P d) p (CuspTransfer.move a c).val =
      CuspDefect.projection (rename P d) p (CuspTransfer.move a b).val := by
  refine ⟨forward a e d he p c b, fun h => ?_⟩
  have hf (i) : f.symm (d i) = e i := by rw [← he, f.symm_apply_apply]
  have h' := forward (a.symm P) d e hf p _ _ h
  rw [CuspTransfer.back, CuspTransfer.back] at h'
  exact h'

lemma relabel (a : PeripheralRelabelling P f) (e d : Fin m ≃ Fin n)
    (he : ∀ i, f (e i) = d i) (p : ℕ) (ρ : MarkedRepresentation P A) :
    test e p (toMarkedClass (a.move P A ρ)) ↔ test d p (toMarkedClass ρ) := by
  have hb (i) : CuspTransfer.move a (boundary P (e i)) = boundary P (d i) := by
    rw [CuspTransfer.move_peripheral, he]
  have heq (i) : (A ∘ f) (e i) = A (d i) := congrArg A (he i)
  constructor
  · intro h i hi c hc hl
    let b := CuspTransfer.move (a.symm P) c
    have hback : CuspTransfer.move a b = c := CuspTransfer.back (a.symm P) c
    have hh : b = boundary P (e i) := by
      refine h i (by rwa [heq]) b ((cap a e d he p b _).mpr ?_) ?_
      · rwa [hback, hb]
      · rwa [heq, CuspTransfer.length, hback]
    exact hback.symm.trans ((congrArg (CuspTransfer.move a) hh).trans (hb i))
  intro h i hi c hc hl
  rw [heq] at hi hl
  have h' := (cap a e d he p c _).mp hc
  rw [hb] at h'
  rw [CuspTransfer.length] at hl
  have h'' := (h i hi _ h' hl).trans (hb i).symm
  have ht := congrArg (CuspTransfer.move (a.symm P)) h''
  rwa [CuspTransfer.back, CuspTransfer.back] at ht

lemma invariant (e : Fin m ≃ Fin n) (p : ℕ) (x y : MarkedClass P A)
    (h : forgetMarking P A x = forgetMarking P A y) :
    test e p x ↔ test e p y := by
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep x
  obtain ⟨τ, rfl⟩ := Quot.exists_rep y
  obtain ⟨a, ha, z, hz⟩ := (bordered_toModuli_eq_iff_markingOrbit P A ρ τ).mp h
  obtain ⟨F, hF, hE⟩ := ha.2
  let r : PeripheralRelabelling P 1 :=
    { deck := a
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hk : toMarkedClass (r.move P A ρ) = toMarkedClass τ :=
    Quot.sound ⟨z, hz⟩
  change test e p (toMarkedClass ρ) ↔ test e p (toMarkedClass τ)
  rw [← hk]
  exact (relabel r e e (fun _ => rfl) p ρ).symm

end Marked

variable {n m g p k : ℕ}
variable (hn : Stable g n) (A : Fin n → ℝ) (hA : ∀ j, 0 ≤ A j)

local notation "S₀" => (W₀).typeData g n hn
local notation "P₀" => (S₀).referencePeripheral

def region (e : Fin m ≃ Fin n) (p : ℕ) : Set (actualWPModuli g n A) :=
  {X | test e p (marking g n A X)}

lemma read (e : Fin m ≃ Fin n) (p : ℕ) (x : MarkedClass (P₀) A) :
    (actualWPStableModuliEquiv g n A hn hA).symm (forgetMarking (P₀) A x) ∈
      region A e p ↔ test e p x := by
  let S := actualWPStableModuliEquiv g n A hn hA
  let X := S.symm (forgetMarking (P₀) A x)
  have hh : forgetMarking (P₀) A (marking g n A X) = S X :=
    (exists_marking g n hn A hA).choose_spec.2 X
  exact invariant e p _ x (hh.trans (S.apply_symm_apply _))

lemma read_good (p : ℕ) (x : MarkedClass (P₀) A) :
    (actualWPStableModuliEquiv g n A hn hA).symm (forgetMarking (P₀) A x) ∈
      admissible g n A p ↔ good p x := read hn A hA (Equiv.refl _) p x


section Measure
include hn hA
set_option maxHeartbeats 1700000 in
-- Keep the original WP quotient, both marked representatives and the native permutation.
theorem permute (f : Equiv.Perm (Fin n)) (p : ℕ) :
    ∃ e : actualWPModuli g n A ≃ᵐ actualWPModuli g n (A ∘ f),
      MeasurePreserving e (actualWPModuliMeasure g n A) (actualWPModuliMeasure g n (A ∘ f)) ∧
      region A f p = e ⁻¹' admissible g n (A ∘ f) p := by
  obtain ⟨Slices, hS⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  obtain ⟨e, a, hM, he⟩ := CuspRelabel.permute hn Slices A hA f
  refine ⟨e, hM, ?_⟩
  ext X
  let S := actualWPStableModuliEquiv g n A hn hA
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (S X)
  have hx : S.symm (toModuli ρ) = X := S.symm_apply_eq.mpr hρ
  have he' := he ρ
  have hB (i) : 0 ≤ (A ∘ f) i := hA (f i)
  rw [(hS g n hn A hA).2, (hS g n hn (A ∘ f) hB).2] at he'
  rw [← hx, mem_preimage]
  refine Iff.trans ?_ (Iff.of_eq (congrArg (fun y => y ∈ admissible g n (A ∘ f) p) he'.symm))
  exact (read hn A hA f p (toMarkedClass ρ)).trans
    ((relabel a (Equiv.refl _) f (fun _ => rfl) p ρ).symm.trans
      (read_good hn _ hB p (toMarkedClass (a.move _ _ ρ))).symm)

lemma pull (hs : Stable g p) (L : Fin p → ℝ) (e : Fin (p + k) ≃ Fin n)
    (he : A ∘ e = Fin.append L (fun _ => 0)) :
    CuspKernel.Pull g p k n A L (region A e p) := by
  have hn' : n = p + k := by simpa using Fintype.card_congr e.symm
  subst n
  obtain ⟨u, hu, hU⟩ := permute hn A hA e p
  unfold CuspKernel.Pull
  rw [region_eq hs, ← he]
  exact ⟨u, hu, hU⟩

end Measure

section Pieces

variable (g) (i : Fin p) (J : Finset (Fin k)) (L : Fin p → ℝ)

def pieces (x : PositiveLengths 1) : ∀ c, Set (CuspKernel.Child g i J L x c) :=
  Fin.cases (region _ (inner g i J) 3) (fun j =>
    Fin.cases (region _ (outer g i J) p) (fun t => Fin.elim0 t) j)

lemma fits (hs : Stable g p) (hL : ∀ j, 0 ≤ L j) (x : PositiveLengths 1) :
    CuspKernel.Pieces g i J L x (pieces g i J L x) := by
  constructor
  · exact pull (g := 0) (stable g i J hs 0) _ (inherited_nonneg g i J L hL x 0)
      (by decide) _ (inner g i J) (inner_lengths g i J L x.val)
  · exact pull (g := g) (stable g i J hs 1) _ (inherited_nonneg g i J L hL x 1)
      hs _ (outer g i J) (outer_lengths g i J L x.val)

end Pieces

end WP.V5.GenuineChildCut.CuspMask
end
