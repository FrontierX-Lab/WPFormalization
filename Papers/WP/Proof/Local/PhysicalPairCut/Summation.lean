import Papers.WP.Proof.Local.PhysicalPairCut.NonzeroMap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.PhysicalPairCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CarrierRootedCut WP.V5.CarrierCut WP.V5.CutSupport WP.V5.BoundedCodes WP.V5.ActualSupportFunctor
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n r : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
  (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
    (Ico 0 (Classes.length l.group (kappa i))))
  (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))



variable (h : DeckRegularity B.surface) (M : ℕ) (P Q : SupportingPieceClassics B hc)
  (R S : ℝ) (j k : ℕ) (f : (Fin j→PSL2)→ℝ≥0∞) (q : (Fin k→PSL2)→ℝ≥0∞)



/-- The actual nonzero support correspondence is a genuine bijection.
Every choice is pinned by the original source component image. -/
def activeRootCarrierEquiv (hf : Measurable f) (hq : Measurable q) :
    Function.support (rootProduct B hc l beta kappa hi hs hd h M R S j k f q)≃
      Function.support (physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q):=
  Equiv.ofBijective (activeRootCarrierMap B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq)
    ⟨activeRootCarrierMap_injective B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq,
      activeRootCarrierMap_surjective B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq⟩

/-- Exact once-only NN reindex from eligible actual children to ORIGINAL
physical pairs represented in the SAME true cut. Zero native terms, arbitrary
NN size and independently measurable tests are all retained. -/
theorem actual_cut_pair_sum_eq_original_physical_pairs (hf : Measurable f) (hq : Measurable q) :
    (∑'a : OrderedRoots B hc l beta kappa hi hs hd M,
      rootProduct B hc l beta kappa hi hs hd h M R S j k f q a)=
    ∑'Y : CarrierImage B hc P,∑'Z : CarrierImage B hc Q,
      physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q (Y,Z):=by
  calc
    _=∑'YZ : CarrierImage B hc P×CarrierImage B hc Q,
        physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q YZ:=by
      apply (activeRootCarrierEquiv B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq).tsum_eq_tsum_of_support
      intro a
      exact (activeRootCarrierMap_spec B hc l beta kappa hi hs hd h M P Q R S j k f q hf hq a).2
    _=_:=ENNReal.tsum_prod' (f:=fun YZ : CarrierImage B hc P×CarrierImage B hc Q=>
      physicalProductInCut B hc l beta kappa hi hs hd h M P Q R S j k f q YZ)

end WP.V5.Stage1.PhysicalPairCut
