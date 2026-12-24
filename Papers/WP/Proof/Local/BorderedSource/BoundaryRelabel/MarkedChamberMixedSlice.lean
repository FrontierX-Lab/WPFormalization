import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberBoundary
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberCusps
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.FiniteTypeCore
import Papers.WP.Proof.Local.BorderedSource.TotalFaces

/-! The restriction lands on the original mixed marked slice, retaining
ambient cusp lengths and the physical lengths of each true chamber side. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.BorderedSource

variable {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
  {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
  (M : CoreMarking S Γ P Q B) (hSub : Deck Γ ≤ Deck R.val)
  {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P₀ L)
  (label : Fin a → Fin n)
  (hLabel : ∀ i, pslConjugateOrInverse (P₀.generator (label i))
    (markedChamberDeckEmbedding (R := R) M hSub (P.generator (Fin.castAdd k i))))

local notation "ι" => markedChamberDeckEmbedding (R := R) M hSub
local notation "r" => restrictMarkedHolonomy ι rho.val

include hLabel in
/-- The same original ambient peripheral, possibly opened to positive
length, remains a physical peripheral of this literal subgroup. -/
theorem actual_markedChamber_restriction_inherited_boundary (i : Fin a)
    (hi : 0 < L (label i)) :
    let d := (r).hom (P.generator (Fin.castAdd k i))
    IsAxial d ∧ physicalLength d = L (label i) ∧ axisSet d ⊆ frontier (coreDomain (r).hom.range) := by
  let T := BorderedWP.markedImage rho
  let f : Deck R.val →* Deck T := rho.val.hom.rangeRestrict
  let x := f (P₀.generator (label i))
  let u := P.generator (Fin.castAdd k i)
  let y := f (ι u)
  have hR : pslConjugateOrInverse y x := by
    obtain ⟨v,hv | hv⟩ := hLabel i
    · have he : y = f v * x * (f v)⁻¹ := by
        simpa only [map_mul,map_inv] using congrArg f hv
      refine ⟨(f v)⁻¹,Or.inl ?_⟩
      rw [he]
      group
    · have he : y = f v * x⁻¹ * (f v)⁻¹ := by
        simpa only [map_mul,map_inv] using congrArg f hv
      refine ⟨(f v)⁻¹,Or.inr ?_⟩
      rw [he]
      group
  have hAx := axial_of_conjugateOrInverse y x hR (rho.property.boundary_axial (label i) hi)
  have hLen : physicalLength (y : PSL2) = L (label i) :=
    (physicalLength_of_conjugateOrInverse T y x hR).symm.trans
      (rho.property.boundary_length (label i) hi)
  have hFront := frontier_of_conjugateOrInverse T y x hR (rho.property.boundary_frontier (label i) hi)
  refine ⟨hAx,hLen,?_⟩
  intro z hz
  have hMem : (r).hom u ∈ (r).hom.range := ⟨u,rfl⟩
  have hBase : z ∈ coreDomain (r).hom.range :=
    axisSet_subset_core (r).hom.range ((r).hom u) hMem hAx hz
  refine ⟨subset_closure hBase,fun hI => (hFront hz).2 ?_⟩
  exact interior_mono (coreDomain_mono (restrictMarkedHolonomy_range_le ι rho.val)) hI

/-- Retained positive physical sides use their literal restricted
translation lengths, even when two sides bear the same ambient cuff. -/
def actualMarkedChamberLengths : Fin (a+k) → ℝ :=
  Fin.append (fun i => L (label i)) (fun j => physicalLength ((r).hom (P.generator (Fin.natAdd a j))))

include hLabel in
/-- Full admissibility on the actual local slice follows from the original
native chamber's fixed marking and ordinary boundary/cusp incidences. -/
theorem actual_markedChamber_restriction_mixedAdmissible
    (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty) :
    BorderedWP.MixedAdmissible P (actualMarkedChamberLengths M hSub rho label) r := by
  let T := actualMarkedChamberLengths M hSub rho label
  have hPos (i : Fin k) : 0 < T (Fin.natAdd a i) := by
    dsimp only [T,actualMarkedChamberLengths]
    rw [Fin.append_right]
    obtain ⟨f,hf,t,ht,hMove⟩ := (actual_markedChamber_restriction_boundary M hSub hNonempty rho i).1
    have hLen : t = physicalLength ((r).hom (P.generator (Fin.natAdd a i))) :=
      psl_period_eq_translationLength _ f hf t ht hMove
    exact hLen ▸ ht
  have hFaith := restrictMarkedHolonomy_faithful ι (markedChamberDeckEmbedding_injective M hSub)
    rho.val rho.property.faithful
  have hDiscrete := restrictMarkedHolonomy_discrete ι rho.val rho.property.discrete
  have hTF := restrictMarkedHolonomy_torsionFree ι rho.val rho.property.torsionFree
  obtain ⟨hCore,hArea⟩ := faithful_discrete_representation_core r hFaith hDiscrete
  refine {
    nonnegative := ?_
    faithful := hFaith
    discrete := hDiscrete
    torsionFree := hTF
    marking := markedChamber_restriction_hasGeometricMarking M hSub rho.val rho.property.marking
    cusps := ?_
    boundary_axial := ?_
    boundary_length := ?_
    boundary_frontier := ?_
    core_interior_nonempty := hCore
    core_finite := hArea }
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => (hPos j).le) i
    simpa only [T,actualMarkedChamberLengths,Fin.append_left] using rho.property.nonnegative (label j)
  · intro b
    rw [actual_markedChamber_restriction_cusps M hSub rho label hLabel]
    constructor
    · rintro ⟨i,hi,v,m,hm,he⟩
      refine ⟨Fin.castAdd k i,v,m,?_,hm,he⟩
      simpa only [T,actualMarkedChamberLengths,Fin.append_left] using hi
    · rintro ⟨i,v,m,hi,hm,he⟩
      revert hi he
      refine Fin.addCases (fun j hz hEq => ?_) (fun j hz _ => ?_) i
      · refine ⟨j,?_,v,m,hm,hEq⟩
        simpa only [T,actualMarkedChamberLengths,Fin.append_left] using hz
      · exact (ne_of_gt (hPos j) hz).elim
  · intro i
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · have hJ : 0 < L (label j) := by
        simpa only [T,actualMarkedChamberLengths,Fin.append_left] using hj
      exact (actual_markedChamber_restriction_inherited_boundary M hSub rho label hLabel j hJ).1
    · exact (actual_markedChamber_restriction_boundary M hSub hNonempty rho j).1
  · intro i
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · have hJ : 0 < L (label j) := by
        simpa only [T,actualMarkedChamberLengths,Fin.append_left] using hj
      simpa only [T,actualMarkedChamberLengths,Fin.append_left] using
        (actual_markedChamber_restriction_inherited_boundary M hSub rho label hLabel j hJ).2.1
    · simp only [actualMarkedChamberLengths,Fin.append_right]
  · intro i
    refine Fin.addCases (fun j hj => ?_) (fun j _ => ?_) i
    · have hJ : 0 < L (label j) := by
        simpa only [T,actualMarkedChamberLengths,Fin.append_left] using hj
      exact (actual_markedChamber_restriction_inherited_boundary M hSub rho label hLabel j hJ).2.2
    · exact (actual_markedChamber_restriction_boundary M hSub hNonempty rho j).2

#print axioms actual_markedChamber_restriction_inherited_boundary
#print axioms actual_markedChamber_restriction_mixedAdmissible

end WP.V5.BoundaryRelabelProposal
