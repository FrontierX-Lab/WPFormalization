import Papers.WP.Proof.Local.TightShortSplit

/-! A shortest surviving geodesic has multiplicity one and is simple. -/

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

theorem power_length (q : MarkedClass P L) (a : Deck R.val)
    (ha : 0 < TightWords.length q (referenceUnorientedWord a)) {m : ℕ} (hm : 0 < m) :
    TightWords.length q (referenceUnorientedWord (a ^ m)) =
      (m : ℝ) * TightWords.length q (referenceUnorientedWord a) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep q
  have he : toMarkedClass ρ = q := hρ
  rw [← he, TightWords.physical] at ha
  rw [← he, TightWords.physical, TightWords.physical, map_pow]
  obtain ⟨f,hf,t,ht,h⟩ := (positive_axial ρ a).mp ha
  have hstep (k : ℕ) (s : ℝ) : ρ.val.hom a ^ k • f s = f (s + k * t) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, h, Nat.cast_succ]
      congr 1
      ring
  have e : physicalLength (ρ.val.hom a) = t :=
    pslWaistLength_eq_period _ f hf t ht h
  rw [e]
  exact pslWaistLength_eq_period _ f hf _ (by positivity) (hstep m)

theorem least_primitive (q : MarkedClass P L)
    (pos : ∀ u, Survives P u → 0 < TightWords.length q u)
    {w : ReferenceUnorientedWord R} (h : Least q w) : Primitive w := by
  obtain ⟨a,ha⟩ := Quot.exists_rep w
  have hw : referenceUnorientedWord a = w := ha
  rw [← hw] at h
  have hn := (survives_deck a).mp h.1
  refine ⟨a,hw,?_,?_⟩
  · intro e
    exact hn (by rw [e]; exact Subgroup.one_mem _)
  intro b m hm he
  have hb : Survives P (referenceUnorientedWord b) := by
    refine (survives_deck b).mpr fun hu => hn ?_
    rw [← he]
    exact Subgroup.pow_mem _ hu m
  have hlo := h.2 _ hb
  rw [← he, power_length q b (pos _ hb) (by omega)] at hlo
  have hk : (2 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith [pos _ hb]

variable (q : MarkedClass P (fun _ => 0)) (Λ : SurfaceGroup)
  (l : SL2Lift (Deck Λ)) [IsCancelSMul l.group ℍ]
  (f : Deck R.val ≃* Deck Λ)
  (hp : ∀ b : Deck R.val,
    TightWords.length q (referenceUnorientedWord b) = physicalLength (f b : PSL2))
  [DiscreteTopology l.group] (F : ℍ ≃ₜ ℍ)
  (hF : ∀ (d : Deck R.val) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
  (hAx : ∀ d : Deck R.val, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))

include l hp hF hAx in
theorem least_simple (pos : ∀ u, Survives P u → 0 < TightWords.length q u)
    {w : ReferenceUnorientedWord R} (h : Least q w) : Simple P w := by
  obtain ⟨e,he⟩ := TightClasses.enumerate q Λ l f hp
  let a : TightClasses.Catalogue q := ⟨⟨w,pos w h.1⟩,least_primitive q pos h⟩
  have e' : w = TightClasses.label Λ l f (e.symm a) := by
    simpa only [e.apply_symm_apply] using he (e.symm a)
  rw [e'] at h ⊢
  exact (TightClasses.simple_iff q Λ l f hp F hF hAx _).mp
    (least_native_simple q Λ l f hp _ h)

end WP.V5.GenuineChildCut.TightMinimum
