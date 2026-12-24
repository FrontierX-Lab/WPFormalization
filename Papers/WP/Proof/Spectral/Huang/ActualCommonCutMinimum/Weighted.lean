import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Embedding

/-! True variable-weight NN summation along the physical pair embedding.
No carrier/cardinality multiplier, extra exchange factor or desired cover
field replaces the actual orbital values. Signed tests are only clipped
per factor here; the original real product requires nonnegative tests. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHCommonMinimum
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance weightedMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance weightedMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)

def targetOrbitalValue {T:ℝ} (t:PairCatalogueTarget B hc l beta T)
    (i:Fin 2) (f:ℝ→ℝ) (S:ℝ):ℝ:=
  ∑alpha∈((targetPiece B hc l beta t i).model.curves.short S).filter
    (FullFilling (targetPiece B hc l beta t i).model (targetPiece B hc l beta t i).boundary),
    primitiveWeight (targetPiece B hc l beta t i).model f S alpha

variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- Weighted physical-pair upper bound through the actual injective map.
Every original weight is retained individually. The NN statement is valid
for arbitrary signed tests with the displayed clips, including zero masses. -/
theorem active_carrier_pair_weighted_sum_le (SP:SupportingPieceClassics B hc)
    (f q:ℝ→ℝ) (T:ℝ) (f0 q0:ℝ→ℝ) (T0 S0:ℝ):
    (∑'p:ActiveCarrierPair B hc l beta SP f q T,
      ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.1) f0 T0)*
        ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.2) q0 S0))≤
    ∑'t:PairCatalogueTarget B hc l beta T,
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f0 T0)*
        ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q0 S0):=by
  obtain ⟨i,_hImages,hValues⟩:=exists_active_carrier_pair_embedding B hc l beta W0 h SP f q T
  let weight(t:PairCatalogueTarget B hc l beta T):ℝ≥0∞:=
    ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f0 T0)*
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q0 S0)
  calc
    _=∑'p:ActiveCarrierPair B hc l beta SP f q T,weight (i p):=by
      apply tsum_congr
      intro p
      exact congrArg₂ (fun x y:ℝ=>ENNReal.ofReal x*ENNReal.ofReal y)
        (hValues p f0 T0).1.symm (hValues p q0 S0).2.symm
    _≤∑'t:PairCatalogueTarget B hc l beta T,weight t:=
      ENNReal.tsum_comp_le_tsum_of_injective i.injective weight

omit W0 h in
/-- Exact removal of the active-event indicator. Inactive original AH
values really give zero per-factor NN weight; no event probability or
geodesic-class cardinal bound is substituted. -/
theorem disjoint_carrier_sum_eq_active (SP:SupportingPieceClassics B hc)
    (f q:ℝ→ℝ) (T:ℝ):
    (∑'Y:CarrierImage B hc SP,∑'Z:CarrierImage B hc SP,
      if Disjoint Y.val Z.val then
        ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP Y) f T)*
          ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP Z) q T) else 0)=
    ∑'p:ActiveCarrierPair B hc l beta SP f q T,
      ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.1) f T)*
        ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.val.2) q T):=by
  let weight(p:CarrierImage B hc SP×CarrierImage B hc SP):ℝ≥0∞:=
    ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.1) f T)*
      ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP p.2) q T)
  have hs:=tsum_subtype {p:CarrierImage B hc SP×CarrierImage B hc SP|
    Disjoint p.1.val p.2.val ∧
    recordWeight B hc l beta (carrierRecord B hc l beta SP p.1) f T≠0 ∧
    recordWeight B hc l beta (carrierRecord B hc l beta SP p.2) q T≠0} weight
  apply (ENNReal.tsum_prod (f:=fun Y Z=>if Disjoint Y.val Z.val then weight (Y,Z) else 0)).symm.trans
  apply Eq.trans _ hs.symm
  apply tsum_congr
  intro p
  by_cases hd:Disjoint p.1.val p.2.val
  · by_cases hf:recordWeight B hc l beta (carrierRecord B hc l beta SP p.1) f T=0
    · simp [weight,hd,hf]
    · by_cases hq:recordWeight B hc l beta (carrierRecord B hc l beta SP p.2) q T=0
      · simp [weight,hd,hq]
      · simp [hd,hf,hq]
  · simp [hd]

/-- The actual complete ORIGINAL physical disjoint-carrier pair sum is
bounded by the genuine finite common-cut two-root expression, with all
variable AH weights and ordered multiplicities retained. -/
theorem disjoint_carrier_sum_le_catalogue (SP:SupportingPieceClassics B hc)
    (f q:ℝ→ℝ) (T:ℝ):
    (∑'Y:CarrierImage B hc SP,∑'Z:CarrierImage B hc SP,
      if Disjoint Y.val Z.val then
        ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP Y) f T)*
          ENNReal.ofReal (recordWeight B hc l beta (carrierRecord B hc l beta SP Z) q T) else 0)≤
    ∑'t:PairCatalogueTarget B hc l beta T,
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f T)*
        ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q T):=by
  rw [disjoint_carrier_sum_eq_active B hc l beta SP f q T]
  exact active_carrier_pair_weighted_sum_le B hc l beta W0 h SP f q T f q T T

end WP.V5.AHCommonMinimum
