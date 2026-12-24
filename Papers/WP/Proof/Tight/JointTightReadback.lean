import Papers.WP.Proof.Tight.JointTightMarkedArc

/-! Read physical simple curves in the all-cusp tight spectrum without minimization. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightReadback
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

open TightGeometry

section Kernel
variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val (0 + n)}
    (ρ : BorderedWP.MarkedRepresentation P
      (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Λ" => BorderedWP.markedImage ρ
local notation "E" => TightWords.deckEquiv ρ

theorem kernel_iff (d : Deck (Λ)) : d ∈ TightTrace.kernel ρ ↔
    word P 0 ((E).symm d) = word P 0 1 := by
  have hf : CuspDefect.freeSet P 0 = range fun j : Fin n => P.generator (Fin.natAdd 0 j) := by
    ext z
    constructor
    · rintro ⟨i,_,rfl⟩
      exact ⟨⟨i.val,by omega⟩,congrArg P.generator (Fin.ext (by simp))⟩
    rintro ⟨i,rfl⟩
    exact ⟨_,Nat.zero_le _,rfl⟩
  rw [TightTrace.kernel,← hf,word_one]
  constructor
  · rintro ⟨b,hb,h⟩
    have he : b = (E).symm d := (E).eq_symm_apply.mpr h
    exact he ▸ hb
  intro h
  exact ⟨_,h,(E).apply_symm_apply d⟩

end Kernel

variable {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X

variable (ρ : BorderedWP.MarkedRepresentation
  (actualWPPeripheral g (0 + n) (wpSlice_admissible X).1)
  (Fin.append (fun _ : Fin 0 => 0) (fun _ : Fin n => 0)))
local notation "Ω" => BorderedWP.markedImage ρ
local notation "F" => TightWords.deckEquiv ρ
local notation "T" => ActualSimpleOriginalCurve (Ω)

theorem of_curve (hρ : toMarkedClass ρ = (q₀)) (a : T) (hn : a.val.deck ∉ TightTrace.kernel ρ) :
    ∃ β : C₀, geodesics.simple β ∧ geodesics.IsProper β ∧
      β.val = referenceUnorientedWord ((F).symm a.val.deck) ∧
      geodesics.length β = a.val.period := by
  let w := referenceUnorientedWord ((F).symm a.val.deck)
  have hp : TightWords.length (q₀) w = a.val.period := by
    rw [← hρ]
    exact TightTrace.period ρ a.val
  let β : C₀ := ⟨w,a.val.period_pos.trans_eq hp.symm⟩
  refine ⟨β,TightMarkedCaps.original_simple ρ a.val a.property _
    ((F).apply_symm_apply a.val.deck),⟨?_,fun i => Fin.elim0 i⟩,rfl,hp⟩
  intro he
  exact hn ((kernel_iff ρ a.val.deck).mpr
    ((TightDictionary.cap_iff (P₀) w (referenceUnorientedWord 1)).mp he))

theorem disjoint (a b : T) (β γ : C₀)
    (he : β.val = referenceUnorientedWord ((F).symm a.val.deck))
    (hf : γ.val = referenceUnorientedWord ((F).symm b.val.deck))
    (hd : Disjoint (pslAxisTrace (Ω) a.val) (pslAxisTrace (Ω) b.val)) :
    geodesics.disjoint β γ := by
  let u : Fin 2 → PSLAxis (Ω) := ![a.val,b.val]
  have h : IsSimpleCut (Ω) u := by
    refine ⟨?_,?_⟩
    · intro i
      fin_cases i
      · exact a.property
      exact b.property
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    exact (hij rfl).elim
  obtain ⟨v,hv,hh⟩ := TightMarkedArc.back ρ u h
  have hh' := TightStatic.apart (P := P₀) (v 0) (v 1) (hv.2 0 1 (by decide))
  change TightWords.Apart (P₀) β.val γ.val
  rw [he,hf]
  rw [hh,hh] at hh'
  exact hh'

theorem disjoint_or_same (a b : T) (β γ : C₀)
    (he : β.val = referenceUnorientedWord ((F).symm a.val.deck))
    (hf : γ.val = referenceUnorientedWord ((F).symm b.val.deck))
    (hne : geodesics.cap β ≠ geodesics.cap γ)
    (hd : Disjoint (pslAxisTrace (Ω) a.val) (pslAxisTrace (Ω) b.val) ∨
      pslConjugateOrInverse a.val.deck b.val.deck) : geodesics.disjoint β γ := by
  rcases hd with hd|hd
  · exact disjoint X ρ a b β γ he hf hd
  apply False.elim
  apply hne
  apply congrArg geodesics.cap
  apply Subtype.ext
  rw [he,hf]
  exact Quot.sound (pslConjugateOrInverse_map (F).symm hd)

end WP.V5.GenuineChildCut.TightReadback
end
