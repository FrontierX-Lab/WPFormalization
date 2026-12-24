import Papers.WP.Proof.Tight.JointCuspCollar

/-! Normalize the planar reference chamber at the prescribed based axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCuff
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

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open CuspCollar PantsTree CuspGuard

variable {n : ℕ} {R S : CofiniteSurfaceGroup}
  (y : ActualSimpleOriginalCurve R.val) (ι : Deck S.val →* Deck R.val)

local notation "U" => CuspGuard.singleton y.val

theorem rebase (v : Vertex R.val (U)) (h : Full (U) v ι) (d : Deck R.val) :
    Full (U) (componentAction R.val (U) d v) ((MulAut.conj d).toMonoidHom.comp ι) := by
  obtain ⟨⟨W, hW⟩, hv⟩ := h
  refine ⟨⟨W.trans (Homeomorph.smul (d : PSL2)), fun u z => ?_⟩, fun k => ?_⟩
  · change (d : PSL2) • W ((u : PSL2) • z) =
      ((d : PSL2) * (ι u : PSL2) * (d : PSL2)⁻¹) • ((d : PSL2) • W z)
    rw [hW, mul_smul, inv_smul_smul, mul_smul]
  change k • (d • v) = d • v ↔ ∃ u, d * ι u * d⁻¹ = k
  constructor
  · intro hk
    have hf : componentAction R.val (U) (d⁻¹ * k * d) v = v := by
      change (d⁻¹ * k * d) • v = v
      rw [mul_smul, mul_smul, hk, inv_smul_smul]
    obtain ⟨u, hu⟩ := (hv _).mp hf
    exact ⟨u, by rw [hu]; group⟩
  rintro ⟨u, rfl⟩
  have hf : ι u • v = v := (hv _).mpr ⟨u, rfl⟩
  rw [mul_smul, inv_smul_smul, mul_smul, hf]

variable (P : PeripheralSystem R.val n) (m : ℕ)

def Based : Prop :=
  ∃ (a : ℕ) (S : CofiniteSurfaceGroup) (Q : PeripheralSystem S.val a)
    (_ : ReferencePants S Q 0) (i j : Fin a) (ι : Deck S.val →* Deck R.val)
    (v : Vertex R.val (U)), i ≠ j ∧ Full (U) v ι ∧
      (ι (Q.generator i) = y.val.deck ∨ ι (Q.generator i) = y.val.deck⁻¹) ∧
      ∀ u, u ≠ i → u ≠ j → word P m (ι (Q.generator u)) = word P m 1

set_option maxHeartbeats 2200000 in
-- The sole incident edge becomes the first distinguished end, the old protected cusp the second.
theorem normalize (A : Fin 1 → PSLAxis R.val)
    (hA : ∀ t, pslConjugateOrInverse (A t).deck y.val.deck)
    (D : MulticurveCutData n 1) (s : Fin 2) (r : Fin n)
    (he : D.edgeVertex (0, s) ≠ D.edgeVertex (0, s.rev))
    (hr : D.cuspVertex r = D.edgeVertex (0, s))
    (hf : ∀ u, D.cuspVertex u = D.edgeVertex (0, s) → u = r ∨ m ≤ u.val)
    (Q : PeripheralSystem S.val (D.boundaryCount (D.edgeVertex (0, s))))
    (T : ReferencePants S Q 0) (v : Vertex R.val A) (hv : Full A v ι)
    (hc : ∀ t : {i : Fin n // D.cuspVertex i = D.edgeVertex (0, s)},
      pslConjugateOrInverse (P.generator t.val)
        (ι (Q.generator (Fintype.equivFin (D.Boundary (D.edgeVertex (0, s))) (.inl t)))))
    (hd : ∀ t : {i : Fin 1 × Fin 2 // D.edgeVertex i = D.edgeVertex (0, s)},
      pslConjugateOrInverse (A t.val.1).deck
        (ι (Q.generator (Fintype.equivFin (D.Boundary (D.edgeVertex (0, s))) (.inr t))))) :
    Based y P m := by
  let c := D.edgeVertex (0, s)
  let E := Fintype.equivFin (D.Boundary c)
  let i := E (.inr ⟨(0, s), rfl⟩)
  let j := E (.inl ⟨r, hr⟩)
  obtain ⟨F, _, hF, _⟩ := original_cut_chambers_of_equal_traces R.val A (U)
    (fun t => (pslAxisTrace_eq_of_conjugateOrInverse (A t) y.val (hA t)).symm)
  have hw : Full (U) (F v) ι := by
    refine ⟨hv.1, fun k => ?_⟩
    rw [← hF, F.injective.eq_iff, hv.2]
  obtain ⟨d, h⟩ := pslConjugateOrInverse_equivalence.trans
    (pslConjugateOrInverse_equivalence.symm (hA 0)) (hd ⟨(0, s), rfl⟩)
  refine ⟨_, S, Q, T, i, j, _, _, ?_, rebase y ι _ hw d⁻¹, ?_, ?_⟩
  · intro hij
    exact Sum.inr_ne_inl (E.injective hij)
  · change ι (Q.generator i) = _ ∨ ι (Q.generator i) = _ at h
    change d⁻¹ * ι (Q.generator i) * d⁻¹⁻¹ = _ ∨ d⁻¹ * ι (Q.generator i) * d⁻¹⁻¹ = _
    rcases h with h|h
    · left
      rw [h]
      group
    right
    rw [h]
    group
  intro u hi hj
  have hconj : pslConjugateOrInverse (ι (Q.generator u))
      (((MulAut.conj d⁻¹).toMonoidHom.comp ι) (Q.generator u)) := ⟨d⁻¹, Or.inl rfl⟩
  refine Eq.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hconj))) ?_
  obtain ⟨a|a, rfl⟩ := E.surjective u
  · refine Eq.trans (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (hc a)))) ?_
    apply (word_one P m _).mpr
    apply Subgroup.subset_normalClosure
    refine ⟨a.val, ?_, rfl⟩
    rcases hf _ a.property with h|h
    · exact (hj (congrArg E (congrArg Sum.inl (Subtype.ext h)))).elim
    exact h
  exfalso
  obtain ⟨⟨t, b⟩, h⟩ := a
  have ht : t = 0 := Subsingleton.elim _ _
  subst t
  have hb : b = s ∨ b = s.rev := by fin_cases s <;> fin_cases b <;> decide
  rcases hb with h'|h'
  · subst b
    exact hi rfl
  exact he (h.symm.trans (congrArg (fun x => D.edgeVertex (0, x)) h'))

set_option maxHeartbeats 2600000 in
-- Work on the physical native cut before conjugating it to the specified lift.
theorem from_shore (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (r : Fin n)
    (h : Shore (CuspPartition.diagram l P (U) (CuspGuard.simple y)) m r) : Based y P m := by
  obtain ⟨s, he, hg, hr, hf⟩ := h
  let κ := prescribedNativeTuple R.val l (U)
  have ht := prescribedNativeTuple_simple_disjoint R.val l (U) (CuspGuard.simple y)
  let D := CuspPartition.diagram l P (U) (CuspGuard.simple y)
  obtain ⟨S, Q, T, v, ι, hv, hc, hd⟩ := planar R l P κ ht.1 ht.2.1 ht.2.2
    (actual_reference_native_finite_area R l) (D.edgeVertex (0, s)) hg
  refine normalize y ι P m _ ?_ D s r he hr hf Q T v hv hc hd
  exact fun _ => (referenceWordClass_eq_iff _ _).mp
    (original_referenceWordClass_native_axis R.val l y.val)

end WP.V5.GenuineChildCut.CuspCuff
end
