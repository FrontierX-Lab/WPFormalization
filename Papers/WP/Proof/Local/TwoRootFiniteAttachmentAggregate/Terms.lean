import Papers.WP.Proof.Local.TwoRootFiniteModelUpper.Source
import Papers.WP.Proof.Local.TwoRootSourceLeading.Model
import Papers.WP.Proof.Local.TwoRootSourceLeading.Genus

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairFiniteAttachment
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.TwoRootLeading WP.V5.Stage1.LeadingLimit
open WP.V5.CutEdgeReindex WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.TwoRootWeighted
open WP.Critical WP.V5.Stage1.PairSourceLeading
open WP.V5.Stage1.PairKernelFold
open WP.V5.Stage1.PairSourceWeight WP.V5.Spectral
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}

def rootLabels {k1 k2:ℕ}(p:SlotPattern (k1+k2))(a0 a1:ℕ):
    Fin (Fintype.card (Vertex p)+1)→ℕ:=fun v=>if v=selectedRoots p 0 then a0 else a1

@[simp] theorem rootLabels_zero {k1 k2:ℕ}(p:SlotPattern (k1+k2))(a0 a1:ℕ):
    rootLabels p a0 a1 (selectedRoots p 0)=a0:=by simp [rootLabels]

@[simp] theorem rootLabels_one {k1 k2:ℕ}(p:SlotPattern (k1+k2))(a0 a1:ℕ):
    rootLabels p a0 a1 (selectedRoots p 1)=a1:=by
  have h10:selectedRoots p 1≠selectedRoots p 0:=fun h=>
    (by decide:(1:Fin 2)≠0) (selectedRoots_injective p h)
  simp only [rootLabels,ite_eq_right h10]

@[simp] theorem rootLabels_zeros {k1 k2:ℕ}(p:SlotPattern (k1+k2)):
    rootLabels p 0 0=(fun _=>0):=by funext v;simp [rootLabels]

/-- The original independent pair model integrand and original physical box,
with separate positive clips and the ONE Jacobian kept literally. -/
def modelIntegral (F:FibreFamily G){k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (h d:Fin (Fintype.card (Vertex p)+1)→ℕ)
    (st0:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1:WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):ℝ≥0∞:=
  ∫⁻x:PositiveLengths (Fintype.card (SlotPattern.Edge p)),
    (let L0:=firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
     let L1:=secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
     ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
       L0.val L0.property R hR j hj (positiveTest f)/
       wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
         (carrierBoundaryLengths (d (selectedRoots p 0)) L0.val))*
     ENNReal.ofReal (sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
       L1.val L1.property S hS k hk (positiveTest q)/
       wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
         (carrierBoundaryLengths (d (selectedRoots p 1)) L1.val))*
     ENNReal.ofReal (fixedModel P G (twoRootSkeleton p (Equiv.refl _))
       ({selectedRoots p 0,selectedRoots p 1}:Finset (Fin (Fintype.card (Vertex p)+1))) h d lam x.val))*
     (∏i,ENNReal.ofReal (x.val i))
     ∂positiveLengthMeasure.restrict (physicalBox (Fintype.card (SlotPattern.Edge p)) W)

/-- Exactly the inherited genus/cusp-index term in the frozen finite model.
The stability and cap guards are ordinary finite-index conditions. -/
def indexTerm (F:FibreFamily G)(M:ℕ){k1 k2:ℕ}(p:SlotPattern (k1+k2))
    (t:(Fin 2→Fin (M+3))×(Fin 2→Fin (M+3)))
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):ℝ≥0∞:=
  let h:=rootLabels p (t.1 0).val (t.1 1).val
  let d:=rootLabels p (t.2 0).val (t.2 1).val
  if hs:WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1) ∧
      WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2) ∧
      2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1≤M+2 ∧
      2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2≤M+2 then
    modelIntegral F p h d hs.1 hs.2.1 R S hR hS j k hj hk f q lam W else 0

def finiteModelValue (F:FibreFamily G)(M:ℕ)
    (R S:ℝ)(hR:0≤R)(hS:0≤S)(j k:ℕ)(hj:0<j)(hk:0<k)
    (f:BorelWindowTest R j)(q:BorelWindowTest S k)(lam W:ℝ):ℝ≥0∞:=
  ∑k1∈Finset.range (M+3),∑k2∈Finset.range (M+3),
    ((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹*
    ∑p:SlotPattern (k1+k2),if (twoRootSkeleton p (Equiv.refl _)).Connected then
      ∑t,indexTerm F M p t R S hR hS j k hj hk f q lam W else 0

/-- The actual single-root attachment mass, with its original factorial
already inside attachmentDensity; no extra factorial is inserted here. -/
def attachmentMass (F:FibreFamily G)(a d:ℕ)(st:WP.Stable 0 (a+d))
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(lam W:ℝ):ℝ≥0∞:=
  ∑i:Fin d,∫⁻L:PositiveLengths d,
    ENNReal.ofReal (attachmentDensity P G lam a L i
      (sourceWPIntegral F 0 a d st L.val L.property R hR j hj (positiveTest f)))*
    ∏s,ENNReal.ofReal (L.val s) ∂positiveLengthMeasure.restrict (physicalBox d W)

def stableAttachmentMass (F:FibreFamily G)(a d:ℕ)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(lam W:ℝ):ℝ≥0∞:=
  if st:WP.Stable 0 (a+d) then attachmentMass F a d st R hR j hj f lam W else 0

end WP.V5.Stage1.PairFiniteAttachment
