import Mathlib
import VersoBlueprint.Attribute
import Papers.WP.Proof.Statements.V5.HigherOrder.Remaining.KernelWeightStatements
import Papers.WP.Proof.HigherOrder.CoordinatePathCoherence

/-! Actual order allocations in FE3 and the source exponential degree path norm.
Extended nonnegative suprema preserve a possibly not-yet-proved finite norm;
this lemma does not assume or produce the downstream full G1 theorem. -/
noncomputable section
open Set Filter
open scoped Topology BigOperators ENNReal
namespace WP.V5.Task2.HigherOrder.Remaining2
open WP WP.HigherOrder WP.V5.Task2.HigherOrder WP.V5.Task2.HigherOrder.Remaining

/-- The exact source weight, including the order-zero convention Z_0^0=1. -/
def pathWeight (M p j : ℕ) (a : ℝ) : ℝ := (p : ℝ)+(M : ℝ)*j/a

/-- Actual exponential-degree coefficient suprema over all admissible a and
all degrees/markings on the same parameter neighborhood. No toReal is used. -/
def rawPathCoefficientSup (P : PsiTheory) (Ω : Set ℂ) (σ0 σ1 : ℝ)
    (M j : ℕ) : FourRow → ℝ≥0∞
  | .profile => ⨆ a ∈ Ioc (0 : ℝ) (σ1-σ0), ⨆ d : List ℕ, ⨆ (_ : 1 ≤ d.length),
      ⨆ z ∈ Ω, ENNReal.ofReal
        (‖ComplexCanonical.profileCoefficient P kernelReferenceRoot z d j‖ /
          (pathWeight M d.length j a^j*Real.exp ((σ0+a)*d.sum)))
  | .cusp => ⨆ a ∈ Ioc (0 : ℝ) (σ1-σ0), ⨆ p : ℕ, ⨆ (_ : 1 ≤ p),
      ⨆ z ∈ Ω, ENNReal.ofReal
        (‖ComplexCanonical.cuspCoefficient P kernelReferenceRoot z p j‖ / pathWeight M p j a^j)
  | .genus => ⨆ a ∈ Ioc (0 : ℝ) (σ1-σ0), ⨆ p : ℕ, ⨆ (_ : 2 ≤ p),
      ⨆ z ∈ Ω, ENNReal.ofReal
        (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z p j‖ / pathWeight M p j a^j)
  | .descent => ⨆ a ∈ Ioc (0 : ℝ) (σ1-σ0), ⨆ z ∈ Ω, ENNReal.ofReal
        (‖ComplexCanonical.genusCoefficient P kernelReferenceRoot z 1 j‖ / pathWeight M 1 j a^j)

/-- The scalar allocation determines both the actual scalar product and its
true shift exponent. The genus factor in the nonseparating rule is unshifted. -/
inductive LinearAllocation where
  | merger (cuspOrder : ℕ)
  | nonseparating (cuspOrder genusOrder : ℕ)

def scalarOrder : LinearAllocation → ℕ
  | .merger i => i
  | .nonseparating i1 i2 => i1+i2

def shiftedScalarOrder : LinearAllocation → ℕ
  | .merger i => i
  | .nonseparating i1 _ => i1

def scalarSupProduct (a : ℕ → FourRow → ℝ≥0∞) : LinearAllocation → ℝ≥0∞
  | .merger i => a i .cusp
  | .nonseparating i1 i2 => a i1 .cusp*max (a i2 .genus) (a i2 .descent)

/-- The exact rational denominator coefficient left after fixing the scalar
and child orders in FE3; all shifted factors have complexity h-1. -/
def linearShiftCoefficient (role : LinearAllocation) (k q : ℕ) : ℂ :=
  PowerSeries.coeff q (((1-PowerSeries.X : PowerSeries ℂ)⁻¹)^(1+shiftedScalarOrder role+k))

/-- The real FE3 merger kernel sum, with the existing negative-degree convention. -/
def mergerChildSummand (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t k other l : ℕ) : ℂ :=
  if 1 ≤ t+tail[other]!+l then
    WP.Analysis.complexWeightCoeff kernelReferenceRoot l z*
      ComplexCanonical.profileCoefficient P kernelReferenceRoot z
        ((t+tail[other]!+l-1)::tail.eraseIdx other) k else 0

def mergerChildSum (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t k other : ℕ) : ℂ :=
  ∑' l : ℕ, mergerChildSummand P z tail t k other l

/-- The nonseparating node pair is exactly u+v=t+l-2, with both degrees nonnegative. -/
def nonseparatingChildSummand (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t k l : ℕ) : ℂ :=
  WP.Analysis.complexWeightCoeff kernelReferenceRoot l z*
    ∑ u ∈ Finset.range (t+l-1), ComplexCanonical.profileCoefficient P kernelReferenceRoot z
      (u::(t+l-2-u)::tail) k

def nonseparatingChildSum (P : PsiTheory) (z : ℂ) (tail : List ℕ) (t k : ℕ) : ℂ :=
  ∑' l : ℕ, nonseparatingChildSummand P z tail t k l

/-- The isolated order-(scalar,child,shift) term from the actual merger/nonsep
recurrence, after summing its labels and kernel/node indices. -/
def allocatedLinearTerm (P : PsiTheory) (z : ℂ) (d : List ℕ) (pivot k q : ℕ)
    (role : LinearAllocation) : ℂ :=
  let tail := d.eraseIdx pivot
  let t := d[pivot]!
  match role with
  | .merger i =>
      ComplexCanonical.kernelA kernelReferenceRoot z*
        ComplexCanonical.cuspCoefficient P kernelReferenceRoot z tail.length i*
        linearShiftCoefficient role k q*
        ∑ other ∈ Finset.range tail.length,
          (2*(tail[other]! : ℂ)+1)*mergerChildSum P z tail t k other
  | .nonseparating i1 i2 =>
      2*ComplexCanonical.kernelA kernelReferenceRoot z*
        ComplexCanonical.cuspCoefficient P kernelReferenceRoot z (tail.length+2) i1*
        ComplexCanonical.genusCoefficient P kernelReferenceRoot z (tail.length+1) i2*
        linearShiftCoefficient role k q*nonseparatingChildSum P z tail t k

/-- A genuine monotone coordinate path; its length and each visited total degree
are fixed by the ordinary raiseDegree equations, without any estimate field. -/
def IsDegreePath (v : ℕ → List ℕ) (dir : ℕ → ℕ) (n : ℕ) (d : List ℕ) : Prop :=
  v 0 = List.replicate d.length 0 ∧ v n = d ∧
  (∀ s < n, (v s).length = d.length ∧ dir s < (v s).length ∧
    v (s+1) = raiseDegree (v s) (dir s))

def allocatedPathNorm (P : PsiTheory) (z : ℂ) (v : ℕ → List ℕ) (dir : ℕ → ℕ)
    (n k q : ℕ) (role : LinearAllocation) : ℝ :=
  ∑ s ∈ Finset.range n, ‖allocatedLinearTerm P z (v s) (dir s) k q role‖

/-- All FE3 scalar allocations, before the separating terms. -/
def fullLinearCoefficient (P : PsiTheory) (z : ℂ) (d : List ℕ) (pivot j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
    if i+k+q = j-1 then allocatedLinearTerm P z d pivot k q (.merger i)+
      ∑ i1 ∈ Finset.range (i+1), allocatedLinearTerm P z d pivot k q (.nonseparating i1 (i-i1)) else 0

def completeComplexJet (P : PsiTheory) (z : ℂ) : ComplexCanonical.HierarchyJet :=
  ⟨ComplexCanonical.formalProfile P kernelReferenceRoot z,
    ComplexCanonical.formalCusp P kernelReferenceRoot z,
    ComplexCanonical.formalGenus P kernelReferenceRoot z⟩

def fullLinearPathNorm (P : PsiTheory) (z : ℂ) (v : ℕ → List ℕ) (dir : ℕ → ℕ)
    (n j : ℕ) : ℝ := ∑ s ∈ Finset.range n, ‖fullLinearCoefficient P z (v s) (dir s) j‖

def fullScalarBudget (a : ℕ → FourRow → ℝ≥0∞) (i : ℕ) : ℝ≥0∞ :=
  a i .cusp+∑ i1 ∈ Finset.range (i+1),
    a i1 .cusp*max (a (i-i1) .genus) (a (i-i1) .descent)

def fullLinearBudget (a : ℕ → FourRow → ℝ≥0∞) (M j : ℕ) (gap : ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range j, ∑ k ∈ Finset.range j, ∑ q ∈ Finset.range j,
    if i+k+q = j-1 then a k .profile*fullScalarBudget a i*
      ENNReal.ofReal ((gap/(M : ℝ))^q/(q.factorial : ℝ)) else 0

/-- The finite possible node degrees of the actual bounded separating component. -/
def boundedNodeDegrees (g : ℕ) (tail : List ℕ) : Finset ℕ :=
  (Finset.range (dimension g (tail.length+1)+1)).filter
    (fun node => node+tail.sum ≤ dimension g (tail.length+1))


end WP.V5.Task2.HigherOrder.Remaining2
