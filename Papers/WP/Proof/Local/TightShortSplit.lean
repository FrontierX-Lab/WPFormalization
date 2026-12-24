import Papers.WP.Proof.Local.TightShortRoots

/-! Minimize before resolving the self-intersection.
Any surviving factor of a primitive closed geodesic with a crossing would be shorter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMinimum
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
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open WP.V5.Local.WordMinimum
open Protected WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

open TightWords CuspShore PrunedWeights CuspAxisTest


def Least (q : MarkedClass P L) (w : ReferenceUnorientedWord R) : Prop :=
  Survives P w ∧ ∀ u, Survives P u → TightWords.length q w ≤ TightWords.length q u

theorem exists_least (q : MarkedClass P L)
    (pos : ∀ u, Survives P u → 0 < TightWords.length q u)
    {w : ReferenceUnorientedWord R} (hw : Survives P w) :
    ∃ v, Primitive v ∧ Least q v := by
  classical
  let b := TightWords.length q w
  let A := {c : {a : Curves q // Primitive a.val} |
    TightWords.length q c.val.val ≤ b ∧ Survives P c.val.val}
  have hf : A.Finite := (TightWords.finite q b).subset fun _ h => h.1
  obtain ⟨v,hp,hv,hb⟩ := short_primitive q hw
  let d : {a : Curves q // Primitive a.val} := ⟨⟨v,pos v hv⟩,hp⟩
  have hd : d ∈ A := ⟨hb,hv⟩
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image hf.toFinset
    (fun z => TightWords.length q z.val.val) ⟨d,hf.mem_toFinset.mpr hd⟩
  obtain ⟨hs,hh⟩ := hf.mem_toFinset.mp hc
  refine ⟨_, c.property, hh, fun u hu => ?_⟩
  obtain ⟨a,ha,ha',hl⟩ := short_primitive q hu
  rcases le_total b (TightWords.length q a) with h | h
  · exact hs.trans (h.trans hl)
  let z : {a : Curves q // Primitive a.val} := ⟨⟨a,pos a ha'⟩,ha⟩
  exact (hmin z (hf.mem_toFinset.mpr ⟨h,ha'⟩)).trans hl

variable (q : MarkedClass P (fun _ => 0)) (Λ : SurfaceGroup)
  (l : SL2Lift (Deck Λ)) [IsCancelSMul l.group ℍ]
  (f : Deck R.val ≃* Deck Λ)
  (hp : ∀ b : Deck R.val,
    TightWords.length q (referenceUnorientedWord b) = physicalLength (f b : PSL2))

include hp in
theorem least_no_return (a : PSLAxis Λ)
    (ha : Least q (referenceUnorientedWord (f.symm a.deck)))
    {s t : ℝ} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period) (hst : s < t)
    (d : Deck Λ) (hd : (d : PSL2) • a.axis s = a.axis t) : False := by
  let b := a.deck * d⁻¹
  have hb : (b : PSL2) • a.axis t = a.axis (s + a.period) := by
    rw [← hd]
    change ((a.deck : PSL2) * (d : PSL2)⁻¹) • _ = _
    rw [mul_smul, inv_smul_smul, a.translates]
  have hl (c : Deck Λ) {u v : ℝ} (h : (c : PSL2) • a.axis u = a.axis v) :
      TightWords.length q (referenceUnorientedWord (f.symm c)) ≤ |u - v| := by
    rw [hp, f.apply_symm_apply]
    exact (physical_lower _ (a.axis u)).trans_eq (by rw [h, a.isometry.dist_eq, Real.dist_eq])
  have he : TightWords.length q (referenceUnorientedWord (f.symm a.deck)) = a.period := by
    rw [hp, f.apply_symm_apply]
    exact pslWaistLength_eq_period _ a.axis a.isometry _ a.period_pos a.translates
  have h : Survives P (referenceUnorientedWord (f.symm b * f.symm d)) := by
    rw [← map_mul, show b * d = a.deck by exact inv_mul_cancel_right _ _]
    exact ha.1
  rcases survives_mul _ _ h with h | h
  · have hi := (ha.2 _ h).trans (hl _ hb)
    rw [he, abs_of_nonpos (by linarith [hs.1,ht.2] : t - (s + a.period) ≤ 0)] at hi
    linarith
  · have hi := (ha.2 _ h).trans (hl _ hd)
    rw [he, abs_of_nonpos (sub_nonpos.mpr hst.le)] at hi
    linarith [hs.1,ht.2]

include hp in
theorem least_native_simple (c : Classes.Primitive l.group)
    (ha : Least q (TightClasses.label Λ l f c)) : TightClasses.NativeSimple Λ l c := by
  let a := nativeReferencePSLAxis Λ l c
  have h {s t : ℝ} (hs : s ∈ Ico 0 a.period) (ht : t ∈ Ico 0 a.period) (hst : s < t)
      (he : OrbitSurface.projection l.group (a.axis s) =
        OrbitSurface.projection l.group (a.axis t)) : False := by
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff l.group _ _).mp he
    apply least_no_return q Λ f hp a ha hs ht hst (l.equivalence d)
    rw [CoherentLift.lift_action]
    exact hd
  intro s hs t ht he
  exact le_antisymm (le_of_not_gt fun e => h ht hs e he.symm)
    (le_of_not_gt fun e => h hs ht e he)

end WP.V5.GenuineChildCut.TightMinimum
