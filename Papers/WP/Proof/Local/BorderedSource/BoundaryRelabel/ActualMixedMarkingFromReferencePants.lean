import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedTwoCuspPants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedMarkedMixedPants
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionNativeDescriptor
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MixedCompletionPrincipalMark
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.ActualCutComponentFamily.Relabel

/-! Every mixed label vector is realized by the original marked reference,
using only actual trinion stock, finite sewing and the genuine coarse cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.MarkedReference WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.V5.CutComponentFamily WP.V5.Local.CuspLabels
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {S : SourceBundle A hc} (W : ClassicalWPSource S)

private theorem exists_actual_marked_trivalent_piece
    {g n : ℕ} (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) (hg : g = 0) (hn : n = 3)
    (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.MarkedRepresentation P L) := by
  subst g
  subst n
  exact exists_actual_prescribed_marked_mixed_pants R P pants L hL

include W in
/-- The original actual reference pants graph, filled by genuine mixed
trinion stock, produces a marked point on each given ordered physical face. -/
theorem exists_actual_mixed_marked_representation_ordered
    (R : CofiniteSurfaceGroup) {a k g : ℕ} (P : PeripheralSystem R.val (a + k))
    (pants : ReferencePants R P g) (L : PositiveLengths k)
    (x : PositiveLengths (pantsDimension g (a + k))) :
    Nonempty (BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin a => 0) L.val)) := by
  let l := surfaceLift R.val
  let _ : DiscreteTopology l.group := lift_discrete (Deck R.val) l
  let _ : IsCancelSMul (Deck R.val) ℍ := native_free_of_torsionFree (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck R.val) l
  let hf := actual_reference_native_finite_area R l
  let C := actualReferencePantsCut R l P pants
  let β := peripheralCuspClassEquiv R.val l P
  let D := cutData l.group C.classes C.injective C.simple C.disjoint hf β
  have hConn := cut_connected l.group C.classes C.injective C.simple C.disjoint hf β
  obtain ⟨root,_⟩ := hConn.1
  have hThree (c : Fin D.components) : D.boundaryCount c = 3 ∧ D.genus c = 0 :=
    actual_pants_cut_boundaryCount_eq_three l.group C.classes C.injective C.simple C.disjoint hf β
      pants.stable rfl C.component_count C.component_topology c
  have hCount : D.components = 2 * g + (a + k) - 2 := by
    have h := Nat.card_congr (componentEquiv l.group C.classes C.injective C.simple C.disjoint hf β)
    rwa [Nat.card_fin,C.component_count,eq_comm] at h
  have hEuler : (∑ c : Fin D.components, D.genus c) + pantsDimension g (a + k) + 1 =
      g + D.components := by
    have hZero : ∑ c : Fin D.components, D.genus c = 0 :=
      Finset.sum_eq_zero (fun c _ => (hThree c).2)
    rw [hZero,zero_add,hCount,pantsDimension]
    have hStable : 2 < 2 * g + (a + k) := pants.stable
    omega
  let st (c : Fin D.components) : Stable (D.genus c) (D.boundaryCount c) := by
    rw [(hThree c).1,(hThree c).2]
    decide
  have hStock (j : Fin (a + k)) : 0 ≤ Fin.append (fun _ : Fin a => (0 : ℝ)) L.val j := by
    refine Fin.addCases ?_ ?_ j
    · simp
    · intro i
      simpa only [Fin.append_right] using (L.property i).le
  let ρ (c : Fin D.components) :
      BorderedWP.MarkedRepresentation
        (W.typeData (D.genus c) (D.boundaryCount c) (st c)).referencePeripheral
        (originalMixedPieceLengths D x.val L.val c) := by
    let S := W.typeData (D.genus c) (D.boundaryCount c) (st c)
    apply Classical.choice (exists_actual_marked_trivalent_piece
      S.reference S.referencePeripheral S.pants (hThree c).2 (hThree c).1 _ ?_)
    intro i
    unfold originalMixedPieceLengths
    change 0 ≤
      originalMixedBoundaryLength D c x.val L.val ((Fintype.equivFin (D.Boundary c)).symm i)
    cases h : (Fintype.equivFin (D.Boundary c)).symm i with
    | inl j => exact hStock j.val
    | inr j => exact (x.property j.val.1).le
  obtain ⟨Γ,l',hDisc,hFree,κ,hi,hs,hd,hf',β',E,_,_,_,hL,_⟩ :=
    original_mixed_chambers_native_completion_descriptor_rooted_of_two_cusp_pants W D
      (hasMarkedTwoCuspPants_actual W) st hConn x L ρ (fun _ => 0) root
  let _ := hDisc
  let _ := hFree
  obtain ⟨_,sur,_,_⟩ :=
    native_mixed_completion_principal_mark D Γ l' κ hi hs hd hf' β' hConn E root hEuler
      R P pants L.val hL
  exact ⟨sur⟩

include W in
/-- An arbitrary original external length vector is realized without
changing a single boundary label, including empty positive or zero parts. -/
theorem exists_actual_mixed_marked_representation
    (R : CofiniteSurfaceGroup) {n g : ℕ} (P : PeripheralSystem R.val n)
    (pants : ReferencePants R P g) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i) :
    Nonempty (BorderedWP.MarkedRepresentation P L) := by
  classical
  let Z : Set (Fin n) := {i | L i = 0}
  let a := Fintype.card Z
  let K : Set (Fin n) := Zᶜ
  let k := Fintype.card K
  let e₀ := ((Fintype.equivFin Z).symm.sumCongr (Fintype.equivFin K).symm)
  let e : Fin (a + k) ≃ Fin n := finSumFinEquiv.symm.trans (e₀.trans (Equiv.sumCompl Z))
  let L' : PositiveLengths k :=
    ⟨fun i => L (((Fintype.equivFin K).symm i).val),
      fun i =>
        lt_of_le_of_ne (hL _) (Ne.symm (((Fintype.equivFin K).symm i).property))⟩
  have he : L ∘ e = Fin.append (fun _ : Fin a => 0) L'.val := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      change L ((Equiv.sumCompl Z) (e₀ (finSumFinEquiv.symm (Fin.castAdd k j)))) =
        Fin.append (fun _ : Fin a => 0) L'.val (Fin.castAdd k j)
      have hj : (finSumFinEquiv.symm (Fin.castAdd k j) : Fin a ⊕ Fin k) = Sum.inl j := by
        apply (finSumFinEquiv : Fin a ⊕ Fin k ≃ Fin (a + k)).injective
        rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_left]
      rw [hj,Fin.append_left]
      exact ((Fintype.equivFin Z).symm j).property
    · intro j
      change L ((Equiv.sumCompl Z) (e₀ (finSumFinEquiv.symm (Fin.natAdd a j)))) =
        Fin.append (fun _ : Fin a => 0) L'.val (Fin.natAdd a j)
      have hj : (finSumFinEquiv.symm (Fin.natAdd a j) : Fin a ⊕ Fin k) = Sum.inr j := by
        apply (finSumFinEquiv : Fin a ⊕ Fin k ≃ Fin (a + k)).injective
        rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
      rw [hj,Fin.append_right]
      rfl
  let x : PositiveLengths (pantsDimension g (a + k)) := ⟨fun _ => 1,fun _ => zero_lt_one⟩
  obtain ⟨ρ⟩ := exists_actual_mixed_marked_representation_ordered W R (reindexPeripheral P e)
    (reindexReferencePants P e pants) L' x
  exact ⟨⟨ρ.val,unindexMixedAdmissible P e L ρ.val (he.symm ▸ ρ.property)⟩⟩

end WP.V5.BoundaryRelabelProposal
