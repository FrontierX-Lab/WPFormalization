import Papers.WP.Proof.Local.NativeRootBudget.Window
import Papers.WP.Proof.Local.GenuineCutSupport.Native
import Papers.WP.Proof.Local.GenuineCutSupport.RootCovariance

/-! Nonzero actual NN fibre forces the universal TRUE component-complexity
cap. Its frame window is used internally; no bound, area or complexity
conclusion is assumed in a source field or permanent theorem premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.NativeRootBudget
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.JointSupport
open WP.V5.Local.WordLines WP.V5.Local.SupportConjugation WP.V5.Local.FixedTuple
open WP.V5.ActualCutFibre WP.V5.ActualSupportFunctor WP.V5.CutCoreDictionary WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.CutSupport
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance nonzeroDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance nonzeroFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {k n:ℕ} (kappa:Fin k→Classes.Primitive l.group) (hi:Function.Injective kappa)
  (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
  (beta:Fin n≃ParabolicCuspClass l.group)
  (c:Fin (cutData B hc l kappa hi hs hd beta).components)
local notation "F"=>MarkedCut.orderedCut l.group kappa
local notation "hS"=>MarkedCut.orderedCut_simple l.group kappa hs
local notation "hD"=>MarkedCut.orderedCut_disjoint l.group kappa hd
local notation "z"=>componentPoint B hc l kappa hi hs hd beta c
local notation "hz"=>GlobalFactory.lift_mem l.group F _
local notation "HF"=>source_lift_finite_area B.surface hc l
local notation "N"=>componentNativeSurface B hc l kappa hi hs hd beta c
local notation "HN"=>actual_regularity (sourceGroup B.surface h) l F z HF hS hD hz
local notation "HC"=>nativeCut_source_core B hc h l F hS hD z hz
local notation "HI"=>pieceDomain_interior_nonempty l.group F z hz

/-- Exact adapter between the existing effective component CoreGroup and
the SAME actual native source group. Only proof fields are ignored. -/
theorem componentCoreGroup_eq_source :
    actualComponentCoreGroup B hc h l kappa hi hs hd beta c=sourceCoreGroup N HN HC HI := by
  apply Subtype.ext
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  apply Set.ext
  intro a
  change a∈(cutSurface (sourceGroup B.surface h) l F z).val.group↔a∈sourceDeck N
  have hg:sourceDeck N=(cutSurface (sourceGroup B.surface h) l F z).val.group:=
    nativeCut_sourceDeck B hc h l F hS hD z hz
  exact ⟨fun ha=>hg.symm ▸ ha,fun ha=>hg ▸ ha⟩

/-- The complete actual frame window, not an arbitrary full tuple, supplies
the universal bound. Nonzero values only trigger the proof by contradiction;
no lower bound, integrability or positivity of a real test is needed. -/
theorem nonzero_component_type_bound (R:ℝ) (hR:0≤R) (j:ℕ)
    (f:(Fin j→PSL2)→ℝ≥0∞) (hf:Measurable f)
    (hn:actualFibre R j f (actualComponentCoreGroup B hc h l kappa hi hs hd beta c)≠0) :
    2*(cutData B hc l kappa hi hs hd beta).genus c+
      (cutData B hc l kappa hi hs hd beta).boundaryCount c≤rootCap R j+2 := by
  by_contra hNo
  have hsum:∀x:PSL2,tupleSum (sourceGroup N HN) R j
      (relativeCoreSubset N (sourceGroup N HN) j) f x=0:=by
    intro x
    unfold tupleSum
    apply ENNReal.tsum_eq_zero.mpr
    intro a
    by_cases ha:a∈relativeCoreSubset N (sourceGroup N HN) j
    · by_cases hx:x∈windowFrames (sourceGroup N HN) R j a
      · exact False.elim (hNo (native_window_root_type_bound B hc h l kappa hi hs hd beta c R hR j a ha x hx))
      · simp only [ha,ite_true,Set.indicator_of_notMem hx]
    · simp only [ha,ite_false]
  have hquot:∀fr,quotientTupleSum (sourceGroup N HN) R j
      (relativeCoreSubset N (sourceGroup N HN) j)
      (relativeCoreSubset_invariant N HN HC (sourceGroup N HN) rfl j) f fr=0:=by
    intro fr
    refine Quotient.inductionOn fr ?_
    exact hsum
  have he:actualFibre R j f (sourceCoreGroup N HN HC HI)=
      ∫⁻fr,quotientTupleSum (sourceGroup N HN) R j
        (relativeCoreSubset N (sourceGroup N HN) j)
        (relativeCoreSubset_invariant N HN HC (sourceGroup N HN) rfl j) f fr
          ∂frameMeasure (sourceGroup N HN):=
    supportCoordinateFibre_eq_source_quotient_fibre N HN HC HI R j f hf
  have hzero:actualFibre R j f (sourceCoreGroup N HN HC HI)=0:=by
    rw [he]
    simp_rw [hquot]
    exact lintegral_zero
  exact hn ((congrArg (actualFibre R j f) (componentCoreGroup_eq_source B hc h l kappa hi hs hd beta c)).trans hzero)

end WP.V5.NativeRootBudget
