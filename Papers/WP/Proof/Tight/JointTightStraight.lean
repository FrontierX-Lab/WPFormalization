import Papers.WP.Proof.Tight.JointTightMarkedMinima
import Papers.WP.Proof.Tight.JointTightStatic
import Papers.WP.Proof.Tight.JointTightPointLaw
import Papers.WP.Proof.Local.TightPartialApart
import Papers.WP.Proof.Local.TightPartialRead
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport

/-! On an all-cusp surface, tighten simple curves in their own capped classes.
Distinct capped classes which admit disjoint simple representatives stay disjoint. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightStraight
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

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification


open TightMarkedCaps TightGeometry TightWords
local notation "E" => markedReferenceDeckEquiv
local notation "Z" => BorderedWP.markedImage

variable {R S : CofiniteSurfaceGroup} {g n : ℕ}
    {P : PeripheralSystem R.val (0 + n)} {Q : PeripheralSystem S.val 0}
    (ρ : BorderedWP.MarkedRepresentation P (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
    (σ : BorderedWP.MarkedRepresentation Q (fun _ => 0))
    (M : Cover R.val S.val)
    (hQ : ∀ i : Fin 0, referenceUnorientedWord (M.deck (P.generator (i.castAdd n))) =
      referenceUnorientedWord (Q.generator i))
    (hproj : ∀ a b, word P 0 a = word P 0 b ↔ pslConjugateOrInverse (M.deck a) (M.deck b))

/-- Both directions of the geometric marking act as covers with trivial kernel. -/
theorem bidirectional :
    (∃ C : Cover R.val (Z ρ), ∀ d, C.deck d = E ρ d) ∧
    (∃ C : Cover (Z ρ) R.val, ∀ d, C.deck (E ρ d) = d) := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have lift {Λ Δ : SurfaceGroup} (e : Deck Λ ≃* Deck Δ) (f : ℍ ≃ₜ ℍ)
      (he : ∀ (d : Deck Λ) (z : ℍ), f ((d : PSL2) • z) = (e d : PSL2) • f z) :
      ∃ C : Cover Λ Δ, ∀ d, C.deck d = e d := by
    refine ⟨⟨e.toMonoidHom,⟨f,f.continuous⟩,e.surjective,he,?_⟩,fun _ => rfl⟩
    intro z w h
    exact ⟨1,map_one _,by rw [Subgroup.coe_one,one_smul]; exact f.injective h⟩
  refine ⟨lift (E ρ) F hF,?_⟩
  obtain ⟨C,hC⟩ := lift (E ρ).symm F.symm (fun d z => by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    change (d : PSL2) • z = (E ρ ((E ρ).symm d) : PSL2) • z
    rw [MulEquiv.apply_symm_apply])
  exact ⟨C,fun d => by rw [hC,MulEquiv.symm_apply_apply]⟩

variable (N : Cover (Z ρ) (Z σ)) (hN : ∀ d, N.deck (E ρ d) = E σ (M.deck d))

include hproj hN in
theorem same_after (a b : PSLAxis R.val) (A B : PSLAxis (Z σ))
    (hA : A.deck = N.deck (E ρ a.deck)) (hB : B.deck = N.deck (E ρ b.deck)) :
    word P 0 a.deck = word P 0 b.deck ↔ pslConjugateOrInverse A.deck B.deck := by
  rw [hA,hB]
  exact reads ρ σ M N hN hproj _ _

include hQ hproj hN in
theorem short_axis (a : PSLAxis R.val) (b : PSLAxis (Z ρ)) (hb : b.deck = E ρ a.deck)
    (h : TightPointLaw.Minimum (toMarkedClass ρ) (referenceUnorientedWord a.deck)) :
    Short N b.axis := by
  have ha := seam_axial σ M hQ hproj a.deck h.1 (fun i => Fin.elim0 i)
  have hax : IsAxial (N.deck b.deck : PSL2) := by rw [hb,hN]; exact ha
  have hn : N.deck b.deck ≠ 1 := by
    intro e
    rw [e,Subgroup.coe_one] at hax
    exact axial_ne_one hax rfl
  refine TightFill.minimize N (short_spectrum ρ) (axes ρ σ M hQ hproj N hN) b hn hax ?_
  intro v hv
  obtain ⟨z,rfl⟩ := (E ρ).surjective v
  have hz : word P 0 z = word P 0 a.deck := by
    apply (reads ρ σ M N hN hproj _ _).mpr
    rw [hv,hb]
    exact pslConjugateOrInverse_equivalence.refl _
  have hle : TightWords.length (toMarkedClass ρ) (referenceUnorientedWord a.deck) ≤
      TightWords.length (toMarkedClass ρ) (referenceUnorientedWord z) := by
    by_contra! hl
    exact hl.ne (congrArg (TightWords.length (toMarkedClass ρ))
      (h.2 (referenceUnorientedWord z) hz hl.le))
  have ht : physicalLength (b.deck : PSL2) = b.period :=
    pslWaistLength_eq_period _ _ b.isometry _ b.period_pos b.translates
  rw [TightWords.physical,TightWords.physical] at hle
  rw [← ht,hb]
  exact hle

include hproj hN in
theorem apart_image (u v : PSLAxis R.val) (hu : Embedded u) (hv : Embedded v)
    (huv : Disjoint (pslAxisTrace R.val u) (pslAxisTrace R.val v))
    (U V : PSLAxis (Z σ))
    (hU : U.deck = N.deck (E ρ u.deck)) (hV : V.deck = N.deck (E ρ v.deck))
    (hne : word P 0 u.deck ≠ word P 0 v.deck) :
    Disjoint (pslAxisTrace (Z σ) U) (pslAxisTrace (Z σ) V) := by
  obtain ⟨c,hc,hhc⟩ := seam_marked ρ u hu
  obtain ⟨d,hd,hhd⟩ := seam_marked ρ v hv
  have hne' := mt (same_after ρ σ M hproj N hN u v U V hU hV).mpr hne
  have hC : N.deck c.deck = U.deck := by rw [hc,hU]
  have hD : N.deck d.deck = V.deck := by rw [hd,hV]
  refine TightFill.apart N c d U V hhc hhd hC hD hne' ?_
  obtain ⟨B,hB⟩ := (bidirectional ρ).1
  refine TightFill.apart B u v c d hu hv (by rw [hB,hc]) (by rw [hB,hd]) ?_ huv
  intro h
  apply hne'
  rw [← hC,← hD]
  obtain ⟨k,h|h⟩ := h
  · exact ⟨N.deck k,Or.inl (by rw [h,map_mul,map_mul,map_inv])⟩
  exact ⟨N.deck k,Or.inr (by rw [h,map_mul,map_mul,map_inv,map_inv])⟩

set_option maxHeartbeats 1600000 in
-- Two markings and four oriented lifts share dependent surface indices.
include hQ hproj hN in
theorem apart_minima (hd : IsLocalHomeomorph N.develop)
    (u v a b : PSLAxis R.val) (hu : Embedded u) (hv : Embedded v)
    (ha : Embedded a) (hb : Embedded b)
    (hta : TightPointLaw.Minimum (toMarkedClass ρ) (referenceUnorientedWord a.deck))
    (htb : TightPointLaw.Minimum (toMarkedClass ρ) (referenceUnorientedWord b.deck))
    (hau : word P 0 a.deck = word P 0 u.deck) (hbv : word P 0 b.deck = word P 0 v.deck)
    (hne : word P 0 u.deck ≠ word P 0 v.deck)
    (huv : Disjoint (pslAxisTrace R.val u) (pslAxisTrace R.val v)) :
    TightWords.Apart P (referenceUnorientedWord a.deck) (referenceUnorientedWord b.deck) := by
  have hu0 : word P 0 u.deck ≠ word P 0 1 := fun e => hta.1 (hau.trans e)
  have hv0 : word P 0 v.deck ≠ word P 0 1 := fun e => htb.1 (hbv.trans e)
  have him (x : PSLAxis R.val) (hx : Embedded x) (h0 : word P 0 x.deck ≠ word P 0 1) :
      ∃ A : PSLAxis (Z σ), A.deck = N.deck (E ρ x.deck) :=
    (seam_target ρ σ M hQ hproj N hN x hx h0 (fun i => Fin.elim0 i)).imp
      (fun _ h => h.1)
  obtain ⟨U,hU⟩ := him u hu hu0
  obtain ⟨V,hV⟩ := him v hv hv0
  obtain ⟨A,hA⟩ := him a ha hta.1
  obtain ⟨B,hB⟩ := him b hb htb.1
  have hAB : Disjoint (pslAxisTrace (Z σ) A) (pslAxisTrace (Z σ) B) := by
    rw [pslAxisTrace_eq_of_conjugateOrInverse U A
      ((same_after ρ σ M hproj N hN u a U A hU hA).mp hau.symm),
      pslAxisTrace_eq_of_conjugateOrInverse V B
      ((same_after ρ σ M hproj N hN v b V B hV hB).mp hbv.symm)]
    exact apart_image ρ σ M hproj N hN u v hu hv huv U V hU hV hne
  obtain ⟨c,hc,hhc⟩ := seam_marked ρ a ha
  obtain ⟨d,hh,hhd⟩ := seam_marked ρ b hb
  have hcd := disjoint_of_developed N hd c d
    (short_axis ρ σ M hQ hproj N hN a c hc hta)
    (short_axis ρ σ M hQ hproj N hN b d hh htb) A B
    (by rw [hc,hA]) (by rw [hh,hB]) hAB
  obtain ⟨C,hC⟩ := (bidirectional ρ).2
  apply TightStatic.apart
  refine TightFill.apart C c d a b hhc hhd (by rw [hc,hC]) (by rw [hh,hC]) ?_ hcd
  intro h
  apply hne
  rw [← hau,← hbv]
  exact congrArg (CuspDefect.projection P 0)
    (show referenceUnorientedWord a.deck = referenceUnorientedWord b.deck from Quot.sound h)

section Classes
variable (q : MarkedClass P (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))

/-- Minimize within the prescribed capped class, using the full positive spectrum. -/
theorem least (w : ReferenceUnorientedWord R)
    (hw : CuspDefect.projection P 0 w ≠ word P 0 1) :
    ∃ v, CuspDefect.projection P 0 v = CuspDefect.projection P 0 w ∧
      ∀ u, CuspDefect.projection P 0 u = CuspDefect.projection P 0 w →
        TightWords.length q v ≤ TightWords.length q u := by
  let f := TightWords.length q
  let B := {x | ∃ v, CuspDefect.projection P 0 v = CuspDefect.projection P 0 w ∧
    f v = x ∧ x ≤ f w}
  have hB : B.Finite := by
    apply (TightMinimum.positive_spectrum q (f w)).subset
    rintro x ⟨v,hv,he,hl⟩
    exact ⟨v,TightPointLaw.positive q (append_zero_lengths 0 n) v
      (fun e => hw (hv.symm.trans e)),he,hl⟩
  obtain ⟨x,⟨v,hv,rfl,hvw⟩,hm⟩ :=
    Set.exists_min_image B id hB ⟨f w,w,rfl,rfl,le_rfl⟩
  refine ⟨v,hv,fun u hu => ?_⟩
  by_cases hle : f u ≤ f w
  · exact hm (f u) ⟨u,hu,rfl,hle⟩
  exact hvw.trans (le_of_not_ge hle)

/-- Any surviving simple word has a genuine embedded axis. -/
theorem axis_of_simple (w : ReferenceUnorientedWord R) (hs : Simple P w)
    (hw : CuspDefect.projection P 0 w ≠ word P 0 1) :
    ∃ a : PSLAxis R.val, Embedded a ∧ referenceUnorientedWord a.deck = w := by
  obtain ⟨c,hc⟩ := hs
  have hi : ¬ ∃ j, boundary P j = c := by
    rintro ⟨j,rfl⟩
    induction j using Fin.addCases with
    | left j => exact Fin.elim0 j
    | right j =>
      apply hw
      rw [← hc]
      exact (CuspDefect.projection_eq_capped (p := 0) (k := n) P
        (boundary P (Fin.natAdd 0 j)).val (referenceUnorientedWord 1)).mpr
        (free_boundary_null (p := 0) (k := n) P j)
  obtain ⟨a,ha⟩ := CuspAxisTest.represent c hi
  exact ⟨a.val,a.property,(congrArg Subtype.val ha).trans hc⟩

theorem simple_least (hg : 2 ≤ g) (D : ReferencePants R P g)
    (u : PSLAxis R.val) (hu : Embedded u) (hu0 : word P 0 u.deck ≠ word P 0 1)
    (v : ReferenceUnorientedWord R) (hv : CuspDefect.projection P 0 v = word P 0 u.deck)
    (hle : ∀ w, CuspDefect.projection P 0 w = word P 0 u.deck →
      TightWords.length q v ≤ TightWords.length q w) : Simple P v := by
  have st : Stable g 0 := by unfold Stable; omega
  let J := actualWPPeripheral g 0 st
  let T := actualWPPants g 0 st
  obtain ⟨A,hd,hJ,hA⟩ := exists_partial_reads P J D T
  have hpr (a b) : word P 0 a = word P 0 b ↔ pslConjugateOrInverse (A.deck a) (A.deck b) :=
    (CuspDefect.projection_eq_capped (p := 0) (k := n) P
      (referenceUnorientedWord a) (referenceUnorientedWord b)).trans (hA _ _)
  obtain ⟨τ,ht⟩ := Quot.exists_rep q
  have hτ : toMarkedClass τ = q := ht
  rw [← hτ] at hle
  have hp := TightPointLaw.positive (toMarkedClass τ) (append_zero_lengths 0 n)
  exact simple_minima τ A hJ hpr T hd (fun _ : Fin 1 => u) (fun _ => hu) (fun _ => hu0)
    (fun _ i => Fin.elim0 i) (.inr 0) v (hp (referenceUnorientedWord u.deck) hu0)
    ⟨hv,hp v (fun e => hu0 (hv.symm.trans e)),fun w hw _ => hle w hw⟩

end Classes

section Actual
variable (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

theorem proper (a : C₀) :
    geodesics.IsProper a ↔ CuspDefect.projection (P₀) 0 a.val ≠ word (P₀) 0 1 := by
  have he : geodesics.cap a =
      jointTightRegions.cycles.nullClass g 0 n (fun _ => 0) (fun _ => 0) X ↔
      CuspDefect.projection (P₀) 0 a.val = word (P₀) 0 1 :=
    TightDictionary.cap_iff (P₀) a.val (referenceUnorientedWord 1)
  exact ⟨fun h => mt he.mpr h.1,fun h => ⟨mt he.mp h,fun i => Fin.elim0 i⟩⟩

set_option maxHeartbeats 1800000 in
-- Unfold the physical length through the dependent moduli section for both minimizers.
theorem exists_tight (hg : 2 ≤ g) (ht : geodesics.NoSimpleLengthTies (X := X))
    (c : C₀) (hc : geodesics.simple c) (hp : geodesics.IsProper c) :
    ∃ d : C₀, geodesics.IsTight d ∧ geodesics.simple d ∧
      geodesics.cap d = geodesics.cap c ∧ geodesics.length d ≤ geodesics.length c := by
  have h0 := (proper X c).mp hp
  obtain ⟨u,hu,he⟩ := axis_of_simple c.val hc h0
  have hu0 : word (P₀) 0 u.deck ≠ word (P₀) 0 1 := by
    exact fun e => h0 ((congrArg (CuspDefect.projection (P₀) 0) he.symm).trans e)
  have hclass : word (P₀) 0 u.deck = CuspDefect.projection (P₀) 0 c.val :=
    congrArg (CuspDefect.projection (P₀) 0) he
  have sim (v) (hv : CuspDefect.projection (P₀) 0 v = CuspDefect.projection (P₀) 0 c.val)
      (hl : ∀ w, CuspDefect.projection (P₀) 0 w = CuspDefect.projection (P₀) 0 c.val →
        TightWords.length (q₀) v ≤ TightWords.length (q₀) w) : Simple (P₀) v :=
    simple_least (q₀) hg (actualWPPants _ _ (wpSlice_admissible X).1) u hu hu0 v
      (hv.trans hclass.symm) (fun w hw => hl w (hw.trans hclass))
  obtain ⟨v,hv,hl⟩ := least (q₀) c.val h0
  have hv0 := fun e => h0 (hv.symm.trans e)
  let d : C₀ := ⟨v,TightPointLaw.positive (q₀) (append_zero_lengths 0 n) v hv0⟩
  have hd : geodesics.simple d := sim v hv hl
  refine ⟨d,(TightPointLaw.tight_iff X d).mpr ⟨hv0,?_⟩,hd,
    (TightDictionary.cap_iff (P₀) v c.val).mpr hv,hl c.val rfl⟩
  intro w hw hs
  have hwc := hw.trans hv
  have hw0 := fun e => h0 (hwc.symm.trans e)
  let a : C₀ := ⟨w,TightPointLaw.positive (q₀) (append_zero_lengths 0 n) w hw0⟩
  have ha : geodesics.simple a := sim w hwc (fun z hz => hs.trans (hl z hz))
  exact congrArg Subtype.val
    (ht a d ha hd ((proper X a).mpr hw0) ((proper X d).mpr hv0)
      (le_antisymm hs (hl w hwc)))

set_option maxHeartbeats 2000000 in
-- The reference cut and the actual marking impose four simultaneous index conversions.
theorem disjoint (hg : 2 ≤ g) (c d a b : C₀) (hc : geodesics.simple c)
    (hd : geodesics.simple d) (ha : geodesics.simple a) (hb : geodesics.simple b)
    (hta : geodesics.IsTight a) (htb : geodesics.IsTight b)
    (hca : geodesics.cap a = geodesics.cap c) (hdb : geodesics.cap b = geodesics.cap d)
    (hne : geodesics.cap c ≠ geodesics.cap d) (hcd : geodesics.disjoint c d) :
    geodesics.disjoint a b := by
  have hta' := (TightPointLaw.tight_iff X a).mp hta
  have htb' := (TightPointLaw.tight_iff X b).mp htb
  have hac := (TightDictionary.cap_iff (P₀) a.val c.val).mp hca
  have hbd := (TightDictionary.cap_iff (P₀) b.val d.val).mp hdb
  have hcn := fun e => hta'.1 (hac.trans e)
  have hdn := fun e => htb'.1 (hbd.trans e)
  obtain ⟨u,hu,eu⟩ := axis_of_simple c.val hc hcn
  obtain ⟨v,hv,ev⟩ := axis_of_simple d.val hd hdn
  obtain ⟨x,hx,ex⟩ := axis_of_simple a.val ha hta'.1
  obtain ⟨y,hy,ey⟩ := axis_of_simple b.val hb htb'.1
  have huv : Disjoint (pslAxisTrace _ u) (pslAxisTrace _ v) := by
    apply TightGoodAxes.disjoint_of_apart (R := actualWPReference g _ (wpSlice_admissible X).1)
    rw [eu,ev]
    exact hcd.1
  have hdiff := mt (TightDictionary.cap_iff (P₀) c.val d.val).mpr hne
  rw [← eu,← ev] at hdiff
  rw [← ex,← eu] at hac
  rw [← ey,← ev] at hbd
  rw [← ex] at hta'
  rw [← ey] at htb'
  have st : Stable g 0 := by unfold Stable; omega
  let J := actualWPPeripheral g 0 st
  let T := actualWPPants g 0 st
  obtain ⟨A,hA,hJ,hr⟩ :=
    exists_partial_reads (P₀) J (actualWPPants _ _ (wpSlice_admissible X).1) T
  have hpr (k l) : word (P₀) 0 k = word (P₀) 0 l ↔
      pslConjugateOrInverse (A.deck k) (A.deck l) :=
    (CuspDefect.projection_eq_capped (p := 0) (k := n) (P₀)
      (referenceUnorientedWord k) (referenceUnorientedWord l)).trans (hr _ _)
  obtain ⟨τ,hτ⟩ := Quot.exists_rep (q₀)
  have he : toMarkedClass τ = (q₀) := hτ
  rw [← he] at hta' htb'
  obtain ⟨ι⟩ := exists_actual_reference_mixed_slice _ J T (fun _ => 0) (fun _ => le_rfl)
  obtain ⟨B,hB,hh⟩ := remark τ ι A hA
  change TightWords.Apart (P₀) a.val b.val
  rw [← ex,← ey]
  exact apart_minima τ ι A hJ hpr B hh hB u v x y hu hv hx hy hta' htb' hac hbd hdiff huv

end Actual

end WP.V5.GenuineChildCut.TightStraight
end
