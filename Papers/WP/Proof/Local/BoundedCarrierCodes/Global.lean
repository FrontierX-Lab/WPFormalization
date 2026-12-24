import Papers.WP.Proof.Local.BoundedCarrierCodes.StarRecords

/-! A true global active-carrier/native-record correspondence at a fixed
original surface. It is not a range subtype, a weak T.orbit surrogate or a
Borel-by-choice WP selector; all carrier objects belong to the original
physical source family. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal
namespace WP.V5.BoundedCodes
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ) (h:DeckRegularity B.surface)
  (l:SL2Lift (sourceDeck B.surface))
local instance globalDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance globalFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group) (SP:SupportingPieceClassics B hc)
  (R:ℝ) (j:ℕ) (f:(Fin j→PSL2)→ℝ≥0∞)

def ActiveStarRecord := {q:StarRecord B hc l beta // starFibre B hc l beta h R j f q≠0}

/-- The actual native fibre of the complete boundary cut of an ORIGINAL
normalized carrier. Equality to other original source presentations is a
separate same-source theorem, never postulated in this definition. -/
def carrierNativeFibre (Y:CarrierImage B hc SP) : ℝ≥0∞:=
  starFibre B hc l beta h R j f (carrierRecord B hc l beta SP Y)

def ActiveCarrier := {Y:CarrierImage B hc SP // carrierNativeFibre B hc h l beta SP R j f Y≠0}

def activeCarrierToRecord (Y:ActiveCarrier B hc h l beta SP R j f) : ActiveStarRecord B hc h l beta R j f:=
  ⟨carrierRecord B hc l beta SP Y.val,Y.property⟩

theorem activeCarrierToRecord_injective : Function.Injective (activeCarrierToRecord B hc h l beta SP R j f) := by
  intro Y Z he
  apply Subtype.ext
  apply carrierRecord_injective B hc l beta SP
  exact congrArg Subtype.val he

theorem activeCarrierToRecord_surjective (hR:0≤R) (hf:Measurable f) :
    Function.Surjective (activeCarrierToRecord B hc h l beta SP R j f) := by
  intro q
  obtain ⟨Y,hY,_⟩:=nonzero_star_unique_short_carrier B hc l beta h SP R hR j f hf q.val q.property
  have hn:carrierNativeFibre B hc h l beta SP R j f Y.val≠0:=by
    change starFibre B hc l beta h R j f (carrierRecord B hc l beta SP Y.val)≠0
    rw [hY]
    exact q.property
  refine ⟨⟨Y.val,hn⟩,?_⟩
  exact Subtype.ext hY

/-- The global bijection is genuine on all nonzero actual native fibres,
with actual surjectivity proved from the physical window/perimeter and
same-record inverse. No record-image subtype manufactures this conclusion. -/
def activeCarrierEquiv (hR:0≤R) (hf:Measurable f) :
    ActiveCarrier B hc h l beta SP R j f≃ActiveStarRecord B hc h l beta R j f:=
  Equiv.ofBijective (activeCarrierToRecord B hc h l beta SP R j f)
    ⟨activeCarrierToRecord_injective B hc h l beta SP R j f,
      activeCarrierToRecord_surjective B hc h l beta SP R j f hR hf⟩

include SP in
theorem activeStarRecord_finite (hR:0≤R) (hf:Measurable f) :
    Finite (ActiveStarRecord B hc h l beta R j f) := by
  let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  letI:=shortCarrierFinite B hc l beta SP W
  let decode:ActiveStarRecord B hc h l beta R j f→ShortCarrier B hc l SP W:=
    fun q=>Classical.choose (nonzero_star_unique_short_carrier B hc l beta h SP R hR j f hf q.val q.property)
  have hd:∀q:ActiveStarRecord B hc h l beta R j f,
      carrierRecord B hc l beta SP (decode q).val=q.val:=
    fun q=>(Classical.choose_spec (nonzero_star_unique_short_carrier B hc l beta h SP R hR j f hf q.val q.property)).1
  apply Finite.of_injective decode
  intro q s hqs
  apply Subtype.ext
  exact (hd q).symm.trans ((congrArg (fun Y:ShortCarrier B hc l SP W=>carrierRecord B hc l beta SP Y.val) hqs).trans (hd s))

theorem activeCarrier_finite (hR:0≤R) (hf:Measurable f) :
    Finite (ActiveCarrier B hc h l beta SP R j f) := by
  letI:=activeStarRecord_finite B hc h l beta SP R j f hR hf
  exact Finite.of_injective (activeCarrierToRecord B hc h l beta SP R j f)
    (activeCarrierToRecord_injective B hc h l beta SP R j f)

/-- Exact native-fibre reindexing over the full active geometric families.
Both active families are genuinely finite; no WP integration or slot-label
normalization is asserted here. -/
theorem tsum_active_carriers_eq_records (hR:0≤R) (hf:Measurable f) :
    (∑'Y:ActiveCarrier B hc h l beta SP R j f,
      carrierNativeFibre B hc h l beta SP R j f Y.val)=
    ∑'q:ActiveStarRecord B hc h l beta R j f,starFibre B hc l beta h R j f q.val := by
  exact (activeCarrierEquiv B hc h l beta SP R j f hR hf).tsum_eq
    (fun q:ActiveStarRecord B hc h l beta R j f=>starFibre B hc l beta h R j f q.val)

end WP.V5.BoundedCodes
