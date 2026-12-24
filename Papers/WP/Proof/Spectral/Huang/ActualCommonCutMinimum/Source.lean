import Papers.WP.Proof.Spectral.Huang.ActualCommonCutMinimum.Weighted
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Partition
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Overlap

/-! ORIGINAL ambient disjoint nonsimple primitive pairs are bounded by
actual short common cuts with their full variable AH weights. The real
primitive pushforward and the physical-pair injection are proved internally;
there is no count/variance/correspondence field or tuple-fibre substitution. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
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
open WP.V5.OrbitalPartition WP.V5.NSSecond WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance sourceMinimumDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sourceMinimumFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- The literal original unbased disjoint-geodesic AH contribution admits
an ACTUAL weighted common-cut upper bound. No pool cardinal multiplies the
sum, and no extra two appears. Nonnegativity is stated only in this NN
branch; arbitrary signed statistics are handled later by genuine H±. -/
theorem original_disjoint_nonsimple_pairs_le_actual_catalogue
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
      if Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
        primitiveWeight B f T gamma.val*primitiveWeight B q T delta.val else 0)≤
    ∑'t:PairCatalogueTarget B hc l beta T,
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f T)*
        ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q T):=by
  obtain ⟨SP,c,r,_hReal,hRecord,hGeom,hWeight⟩:=
    exists_actual_weighted_record_pair_partition W0 B hc h l beta
  let pool:Finset (CarrierImage B hc SP):=(nonsimpleCatalogue B T).image c
  let cr:=carrierRecord B hc l beta SP
  have hr(gamma:{gamma:B.curves.Primitive//¬SimpleTrace B gamma}):r gamma=cr (c gamma):=by
    exact ((hRecord gamma).2 _ (carrier_record_image B hc l beta SP (c gamma))).symm
  have hPool:(nonsimpleCatalogue B T).image r=pool.image cr:=by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro gamma _hgamma
    exact hr gamma
  have hPush(V:StarRecord B hc l beta→ℝ):
      (∑s∈(nonsimpleCatalogue B T).image r,V s)=∑Y∈pool,V (cr Y):=by
    rw [hPool,Finset.sum_image]
    intro Y _hY Z _hZ he
    exact carrierRecord_injective B hc l beta SP he
  have hDisj:=hWeight T f q (fun U V=>if Disjoint U V then 1 else 0)
  simp_rw [hGeom] at hDisj
  simp only [ite_mul,one_mul,zero_mul] at hDisj
  rw [hPush] at hDisj
  simp_rw [hPush] at hDisj
  have hImage(Y:CarrierImage B hc SP):recordImage B hc l beta (cr Y)=Y.val:=
    carrier_record_image B hc l beta SP Y
  simp_rw [hImage] at hDisj
  let weight(Y Z:CarrierImage B hc SP):ℝ≥0∞:=
    if Disjoint Y.val Z.val then
      ENNReal.ofReal (recordWeight B hc l beta (cr Y) f T)*
        ENNReal.ofReal (recordWeight B hc l beta (cr Z) q T) else 0
  have hTerm(Y Z:CarrierImage B hc SP):
      0≤(if Disjoint Y.val Z.val then
        recordWeight B hc l beta (cr Y) f T*recordWeight B hc l beta (cr Z) q T else 0):=by
    split_ifs
    · exact mul_nonneg (recordWeight_nonnegative B hc l beta _ f T hf)
        (recordWeight_nonnegative B hc l beta _ q T hq)
    · exact le_refl 0
  have hNN:ENNReal.ofReal (∑Y∈pool,∑Z∈pool,
      if Disjoint Y.val Z.val then
        recordWeight B hc l beta (cr Y) f T*recordWeight B hc l beta (cr Z) q T else 0)=
      ∑Y∈pool,∑Z∈pool,weight Y Z:=by
    rw [ENNReal.ofReal_sum_of_nonneg (fun Y _=>Finset.sum_nonneg (fun Z _=>hTerm Y Z))]
    apply Finset.sum_congr rfl
    intro Y _hY
    rw [ENNReal.ofReal_sum_of_nonneg (fun Z _=>hTerm Y Z)]
    apply Finset.sum_congr rfl
    intro Z _hZ
    by_cases hd:Disjoint Y.val Z.val
    · simp only [weight,hd,ite_true]
      exact ENNReal.ofReal_mul (recordWeight_nonnegative B hc l beta _ f T hf)
    · simp only [weight,hd,ite_false,ENNReal.ofReal_zero]
  calc
    _=ENNReal.ofReal (∑Y∈pool,∑Z∈pool,
      if Disjoint Y.val Z.val then
        recordWeight B hc l beta (cr Y) f T*recordWeight B hc l beta (cr Z) q T else 0):=
      congrArg ENNReal.ofReal hDisj
    _=∑Y∈pool,∑Z∈pool,weight Y Z:=hNN
    _≤∑Y∈pool,∑'Z:CarrierImage B hc SP,weight Y Z:=
      Finset.sum_le_sum (fun Y _=>ENNReal.sum_le_tsum pool)
    _≤∑'Y:CarrierImage B hc SP,∑'Z:CarrierImage B hc SP,weight Y Z:=ENNReal.sum_le_tsum pool
    _≤_:=disjoint_carrier_sum_le_catalogue B hc l beta W0 h SP f q T

/-- ORIGINAL ambient NS product is bounded by the actual common-cut AH
expression plus the literal intersecting/coincident remainder. The source
pair weights and every repetition remain; no statistics result is assumed.
This is the pointwise bridge for the nonnegative second-moment branch. -/
theorem original_nonsimple_product_le_actual_catalogue_add_overlap
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (nonsimpleOrbital B f T*nonsimpleOrbital B q T)≤
    (∑'t:PairCatalogueTarget B hc l beta T,
      ENNReal.ofReal (targetOrbitalValue B hc l beta t 0 f T)*
        ENNReal.ofReal (targetOrbitalValue B hc l beta t 1 q T))+
      ENNReal.ofReal |intersectingPairSum B f q T|:=by
  let disj:ℝ:=∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
    if Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
      primitiveWeight B f T gamma.val*primitiveWeight B q T delta.val else 0
  have hSplit:nonsimpleOrbital B f T*nonsimpleOrbital B q T=
      disj+intersectingPairSum B f q T:=by
    rw [nonsimple_product_eq_primitive_pairs]
    unfold disj intersectingPairSum
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro gamma _hgamma
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro delta _hdelta
    by_cases hd:Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val)
    · simp only [hd,not_true_eq_false,ite_true,ite_false,add_zero]
    · simp only [hd,not_false_eq_true,ite_true,ite_false,zero_add]
  rw [hSplit]
  exact ENNReal.ofReal_add_le.trans
    (add_le_add (original_disjoint_nonsimple_pairs_le_actual_catalogue B hc l beta W0 h f q T hf hq)
      (ENNReal.ofReal_le_ofReal (le_abs_self _)))

end WP.V5.AHCommonMinimum
