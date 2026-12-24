import Papers.WP.Proof.Tight.JointCuspShore
/-! Membership of each candidate simple curve in the actual labelled
mapping-class orbit of its separating descriptor. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspClass

open Set Function WP.External WP.V5.Local.WPSource
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.V5.Local.Statements WP.V5.Local.WordMinimum
open PantsLeaf CuspPartition CuspShore Protected

variable {g p k : ℕ} (i : Fin p) (J : Finset (Fin k))

local notation "N" => p + (k + 1)
local notation "D" => cut g i J

lemma single {B : MulticurveCutData N 1}
    (hc : B.ConnectedWithin Finset.univ)
    (hχ : (∑ c, B.genus c) + 1 + 1 = g + B.components)
    (b : Bool) (v : Fin B.components)
    (h₀ : B.edgeVertex (0, side b 0) = v) (h₁ : B.edgeVertex (0, side b 1) ≠ v)
    (hg : B.genus v = 0) (hp : ∀ m, B.cuspVertex m = v ↔ (D).cuspVertex m = 0) :
    Nonempty (B.Isomorphism (D)) := by
  let f (t) := B.edgeVertex (0, side b t)
  have hne : f 0 ≠ f 1 := fun h => h₁ (h.symm.trans h₀)
  have hbij : Bijective f := by
    constructor
    · intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      rfl
    intro w
    obtain ⟨s, hs⟩ := singleton_cover hc w
    refine ⟨(side b).symm s, ?_⟩
    dsimp [f]
    rw [(side b).apply_symm_apply]
    exact hs
  let e := Equiv.ofBijective f hbij
  have h₀' : e 0 = v := h₀
  have h₂ : B.components = 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  have h₃ : B.genus (e 1) = g := by
    rw [← Equiv.sum_comp e B.genus, Fin.sum_univ_two, h₀', hg] at hχ
    omega
  suffices h : (cut g i J).Isomorphism B from ⟨h.symm⟩
  refine ⟨e, fun _ => b, ?_, ?_, ?_⟩
  · intro t
    change Fin 2 at t
    fin_cases t
    · exact (congrArg B.genus h₀').trans hg
    exact h₃
  · intro m
    change e ((D).cuspVertex m) = B.cuspVertex m
    have h := hp m
    generalize (D).cuspVertex m = j at h ⊢
    change Fin 2 at j
    fin_cases j
    · exact h₀'.trans (h.mpr rfl).symm
    obtain ⟨q, hq⟩ := e.surjective (B.cuspVertex m)
    fin_cases q
    · exact (show (1 : Fin 2) ≠ 0 by decide) (h.mp (hq.symm.trans h₀')) |>.elim
    exact hq
  · intro t s
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    rfl

lemma of_partition {B : MulticurveCutData N 1}
    (hc : B.ConnectedWithin Finset.univ)
    (hχ : (∑ c, B.genus c) + 1 + 1 = g + B.components)
    (hp : IsPartition B p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0))
    (hj : ∀ a : Fin k, a ∈ J ↔
      B.cuspVertex (Fin.natAdd p a.succ) = B.cuspVertex (Fin.castAdd (k + 1) i)) :
    Nonempty (B.Isomorphism (D)) := by
  obtain ⟨s, hne, hg, hi, hz, hS⟩ := hp
  have he (m : Fin N) : B.cuspVertex m = B.edgeVertex (0, s) ↔ (D).cuspVertex m = 0 := by
    induction m using Fin.addCases with
    | left j =>
      rw [outer_vertex]
      by_cases h : j = i
      · subst j
        simp [hi]
      rw [ite_eq_right h]
      constructor
      · intro h'
        rcases hS _ h' with h' | h'
        · exact (h (Fin.castAdd_injective _ _ h')).elim
        · exact (not_le.mpr j.isLt h').elim
      · intro h'
        exact ((show (1 : Fin 2) ≠ 0 by decide) h').elim
    | right j =>
      induction j using Fin.cases with
      | zero => exact iff_of_true hz (distinguished g i J)
      | succ j =>
        rw [free_vertex, ← hi, ← hj]
        by_cases h : j ∈ J <;> simp [h]
  fin_cases s
  · exact single i J hc hχ false _ rfl (Ne.symm hne) hg he
  · exact single i J hc hχ true _ rfl (Ne.symm hne) hg he

variable {R : CofiniteSurfaceGroup} (l : SL2Lift (Deck R.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem R.val (p + (k + 1))) (T : ReferencePants R P g)

set_option maxHeartbeats 1800000 in
-- Evaluate the complete native cut against the physical reference genus.
include T in
theorem classify (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (hp : IsPartition (diagram l P b hb) p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0))
    (hj : ∀ a : Fin k, a ∈ J ↔
      (diagram l P b hb).cuspVertex (Fin.natAdd p a.succ) =
        (diagram l P b hb).cuspVertex (Fin.castAdd (k + 1) i)) :
    Nonempty ((diagram l P b hb).Isomorphism (cut g i J)) := by
  let hs := prescribedNativeTuple_simple_disjoint R.val l b hb
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P T
  have hχ := cut_euler l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2 hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, hg] at hχ
  exact of_partition i J (B:=diagram l P b hb)
    (cut_connected l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2 hf β)
    hχ hp hj

set_option maxHeartbeats 2400000 in
-- The native tuple and the induced chamber incidences share their index set.
theorem orbit (M : GeometricMarkingGroup P) (B C : Fin 1 → PSLAxis R.val)
    (hB : IsSimpleCut R.val B) (hC : IsSimpleCut R.val C)
    (e : (diagram l P B hB).Isomorphism (cut g i J))
    (e' : (diagram l P C hC).Isomorphism (cut g i J)) :
    referenceUnorientedWord (C 0).deck ∈ ReferenceWordOrbit M (B 0).deck := by
  let K := diagram l P B hB
  let hs := prescribedNativeTuple_simple_disjoint R.val l B hB
  have hR (v : Fin K.components) :
      ∃ (T : CofiniteSurfaceGroup) (Q : PeripheralSystem T.val (K.boundaryCount v)),
        Nonempty (ReferencePants T Q (K.genus v)) := by
    have st : Stable (K.genus v) (K.boundaryCount v) :=
      native_marked_vertex_stable l.group (prescribedNativeTuple R.val l B) hs.1 hs.2.1 hs.2.2
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P) v
    exact ⟨_, _, ⟨actualWPPants _ _ st⟩⟩
  obtain ⟨q, hk⟩ :=
    original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
      R P l B C hB hC M (e.trans e'.symm) hR
  have hsur : Surjective (mappingClassOf P M) := by
    let _ : M.inner.Normal := M.inner_normal
    exact QuotientGroup.mk'_surjective M.inner
  obtain ⟨u, rfl⟩ := hsur q
  have he : referenceWordClass (u.val (B 0).deck) = referenceWordClass (C 0).deck := hk 0
  exact ⟨u, Quot.sound ((referenceWordClass_eq_iff _ _).mp he)⟩

end WP.V5.GenuineChildCut.CuspClass
end
