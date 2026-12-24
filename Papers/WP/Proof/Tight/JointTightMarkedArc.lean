import Papers.WP.Proof.Tight.JointTightTrace
import Papers.WP.Proof.Tight.JointTightExtension

/-! A simple crossing witness supplies a genuine short embedded arc on
the marked punctured surface, escaping the exact filling kernel. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMarkedArc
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

open TightTrace TightGeometry

section Marked
variable {R S : CofiniteSurfaceGroup} {n r : ℕ}
    {P : PeripheralSystem R.val (0 + n)}
    (ρ : BorderedWP.MarkedRepresentation P
      (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Λ" => BorderedWP.markedImage ρ
local notation "e₀" => TightWords.deckEquiv ρ

theorem transport (u : Fin r → PSLAxis R.val) (hu : IsSimpleCut R.val u) :
    ∃ A : Fin r → PSLAxis (Λ), IsSimpleCut (Λ) A ∧ ∀ i, (A i).deck = (e₀) (u i).deck := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  obtain ⟨A,hA,hS⟩ := exists_geometrically_transported_simple_axes R.val (Λ) u hu
    (e₀) F hF (fun i => marked_reference_axis_is_axial ρ l (u i))
  exact ⟨A,hS,hA⟩

lemma back_axial (a : PSLAxis (Λ)) : IsAxial ((e₀).symm a.deck : PSL2) := by
  let d := (e₀).symm a.deck
  have he : (e₀) d = a.deck := (e₀).apply_symm_apply a.deck
  have ha : IsAxial (a.deck : PSL2) :=
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hn : (d : PSL2) ≠ 1 := by
    intro h
    apply axial_ne_one ha
    rw [← he, show d = 1 from Subtype.ext h,map_one,Subgroup.coe_one]
  by_contra h
  obtain ⟨i,c,m,hm,hc⟩ := (P.complete d).mp
    ((parabolic_iff_not_axial_of_deck R.val _ d.property hn).mpr h)
  apply parabolic_not_axial _ ha
  rw [← he]
  apply (ρ.property.cusps d).mpr
  exact ⟨i,c,m,congrFun (append_zero_lengths 0 n) i,hm,hc⟩

theorem back (A : Fin r → PSLAxis (Λ)) (hA : IsSimpleCut (Λ) A) :
    ∃ u : Fin r → PSLAxis R.val, IsSimpleCut R.val u ∧ ∀ i, (u i).deck = (e₀).symm (A i).deck := by
  obtain ⟨F,_,hF⟩ := ρ.property.marking
  have ha (d : Deck (Λ)) (z : ℍ) : F.symm ((d : PSL2) • z) =
      ((e₀).symm d : PSL2) • F.symm z := by
    apply F.injective
    rw [F.apply_symm_apply,hF,F.apply_symm_apply]
    change (d : PSL2) • z = ((e₀) ((e₀).symm d) : PSL2) • z
    rw [MulEquiv.apply_symm_apply]
  obtain ⟨u,hu,hs⟩ := exists_geometrically_transported_simple_axes (Λ) R.val A hA
    (e₀).symm F.symm ha (fun i => back_axial ρ (A i))
  exact ⟨u,hs,hu⟩

lemma disjoint {Ω : SurfaceGroup} (A : Fin r → PSLAxis Ω) (a : PSLAxis Ω)
    (hn : ¬(TightTurn.hits A a).Nonempty) (i : Fin r) :
    Disjoint (pslAxisTrace Ω a) (pslAxisTrace Ω (A i)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨_,⟨t,rfl⟩,rfl⟩ hx
  exact hn ⟨t, fun h => h (mem_iUnion.mpr ⟨i,hx⟩)⟩

lemma hits (A : Fin r → PSLAxis (Λ)) (hA : IsSimpleCut (Λ) A)
    (a : PSLAxis (Λ)) (ha : TightMarkedCaps.Embedded a) (i : Fin r)
    (h : ¬TightWords.Apart P (referenceUnorientedWord ((e₀).symm a.deck))
      (referenceUnorientedWord ((e₀).symm (A i).deck))) : (TightTurn.hits A a).Nonempty := by
  by_contra hn
  let B : Fin 2 → PSLAxis (Λ) := ![a,A i]
  have hs : IsSimpleCut (Λ) B := by
    refine ⟨?_,?_⟩
    · intro j
      fin_cases j
      · exact ha
      exact hA.1 i
    intro j k hj
    fin_cases j <;> fin_cases k
    · exact (hj rfl).elim
    · exact disjoint A a hn i
    · exact (disjoint A a hn i).symm
    exact (hj rfl).elim
  obtain ⟨u,hu,he⟩ := back ρ B hs
  apply h
  have h' := TightStatic.apart (P := P) (u 0) (u 1) (hu.2 0 1 (by decide))
  rw [he,he] at h'
  exact h'

end Marked

variable {g n r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0+n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0+n) (L₀) X

theorem marked (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (ρ : BorderedWP.MarkedRepresentation (P₀) (L₀)) :
    ∃ A : Fin r → PSLAxis (BorderedWP.markedImage ρ),
      IsSimpleCut _ A ∧ ∀ i, referenceUnorientedWord
        ((TightWords.deckEquiv ρ).symm (A i).deck) = (Γ i).val := by
  obtain ⟨u,hu,hw,_⟩ := TightGoodAxes.exists_axes Γ hΓ
  obtain ⟨A,hA,he⟩ := transport ρ u hu
  refine ⟨A,hA,fun i => ?_⟩
  rw [he, MulEquiv.symm_apply_apply, hw]

lemma distinct (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (γ : C₀) (hu : geodesics.IsTight γ) (ho : γ ∉ Set.range Γ) (i : Fin r) :
    CuspDefect.projection (P₀) 0 (Γ i).val ≠ CuspDefect.projection (P₀) 0 γ.val := by
  intro he
  apply ho
  refine ⟨i,Subtype.ext ?_⟩
  rcases le_total (geodesics.length (Γ i)) (geodesics.length γ) with h|h
  · exact ((TightPointLaw.tight_iff X γ).mp hu).2 _ he h
  exact (((TightPointLaw.tight_iff X (Γ i)).mp (hΓ.2.1 i).2.1).2 _ he.symm h).symm

set_option maxHeartbeats 1000000 in
-- The exact cap equality is checked on the two marked axes, preserving the input prefix.
theorem arc (hg : 2 ≤ g) (_ht : geodesics.NoSimpleLengthTies (X := X))
    (b : ℝ) (Γ : Fin r → C₀) (hΓ : geodesics.GoodTuple Γ)
    (hbound : ∀ i, geodesics.length (Γ i) ≤ b)
    (γ : C₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
    (hs : geodesics.simple γ) (ho : γ ∉ Set.range Γ)
    (hx : ∃ i, ¬geodesics.disjoint γ (Γ i)) :
    ∃ ρ : BorderedWP.MarkedRepresentation (P₀) (L₀), toMarkedClass ρ = (q₀) ∧
      ∃ A : Fin r → PSLAxis (BorderedWP.markedImage ρ), IsSimpleCut _ A ∧
        (∀ i, referenceUnorientedWord ((TightWords.deckEquiv ρ).symm (A i).deck) = (Γ i).val) ∧
        (∀ i, (A i).period ≤ b) ∧ TightShortArc.Arc A (kernel ρ) (geodesics.length γ) := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (q₀)
  have he : toMarkedClass ρ = (q₀) := hρ
  obtain ⟨A,hA,hw⟩ := marked X Γ hΓ ρ
  refine ⟨ρ,he,A,hA,hw,?_,?_⟩
  · intro i
    rw [← period ρ (A i),hw,he]
    exact hbound i
  let Γ' : Fin 1 → C₀ := fun _ => γ
  have hg' : geodesics.GoodTuple Γ' :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨hp,hu,hs,hu.1,fun b => Fin.elim0 b⟩,
      fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨B,hB,hb⟩ := marked X Γ' hg' ρ
  let a := B 0
  have ha : referenceUnorientedWord ((TightWords.deckEquiv ρ).symm a.deck) = γ.val := hb 0
  have hl : geodesics.length γ = a.period := by
    rw [← period ρ a,ha,he]
    rfl
  obtain ⟨i,hi⟩ := hx
  have hh := hits ρ A hA a (hB.1 0) i (by rw [ha,hw]; exact hi)
  have st : Stable g 0 := by unfold Stable; omega
  obtain ⟨N,hr⟩ := exists_cover ρ (actualWPPeripheral g 0 st)
    (actualWPPants g (0+n) (wpSlice_admissible X).1) (actualWPPants g 0 st)
  rw [hl,kernel_eq ρ N hr]
  apply TightHit.hit N (short_spectrum ρ) (axes ρ N hr) (axial (actualWPPeripheral g 0 st))
    A hA a (strict ρ N hr a (by rw [ha,he]; exact (TightPointLaw.tight_iff X γ).mp hu)) _ hh
  intro j hj
  apply distinct X Γ hΓ γ hu ho j
  rw [← hw,← ha]
  apply (hr _ _).mpr
  rw [MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
  exact hj

end WP.V5.GenuineChildCut.TightMarkedArc
end
