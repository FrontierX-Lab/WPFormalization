import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Overlap
import Papers.WP.Proof.Local.PhysicalCarrierCountSource.PositiveCompact
import Papers.WP.Proof.Local.CarrierCountEnvelope.PositiveCompact

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.NSSecond
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.SupportConjugation

/-- Actual weighted intersecting/coincident geodesic pairs are bounded by
ONE constant per genuine bounded carrier. All primitive, repetition and
native-double bounds are supplied INTERNALLY before every original test. -/
theorem uniform_actual_intersecting_pairs (T:ℝ)(hT:0≤T):
 ∃D:ℝ,0<D ∧∀(B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
  (_l:SL2Lift (sourceDeck B.surface)),
 ∃(SP:SupportingPieceClassics B hc)(J:IntersectingPair B→CarrierImage B hc SP),
 (∀Y∈(pairCatalogue B T).image J,
   ∃(P:IntrinsicPiece B)(_RP:IntrinsicRegionData B P)(_BP:IntrinsicBoundaryData B P),
    P.point '' intrinsicInterior P.model=Y.val ∧
    P.model.surface.area univ≤ENNReal.ofReal (4*T) ∧boundaryLength P.boundary≤4*T) ∧
 ∀(f g:ℝ→ℝ)(b0 b1:ℝ),0≤b0 →0≤b1 →
  (∀x,|f x|≤b0)→(∀x,|g x|≤b1)→
  |intersectingPairSum B f g T|≤D*b0*b1*(((pairCatalogue B T).image J).card:ℝ):=by
 obtain ⟨C,hC,hCount⟩:=uniform_contained_catalogue_count.{u,v} (4*T) T (by positivity)
 let D:=C^2*(2*(⌊2*T⌋₊:ℝ))^2+1
 have hD:0<D:=by dsimp [D];positivity
 refine ⟨D,hD,?_⟩
 intro B hc l
 obtain ⟨SP,J,hJ⟩:=exists_intersecting_pair_carriers B hc l
 refine ⟨SP,J,?_,?_⟩
 · intro Y hY
   obtain ⟨p,hp,hpY⟩:=Finset.mem_image.mp hY
   obtain ⟨P,hP,hA,hW⟩:=hJ p
   obtain ⟨h0,h1⟩:=(mem_pairCatalogue B T p).mp hp
   have h0':B.curves.length p.val.1.val≤T:=
    (B.curves.mem_short T _).mp (Finset.mem_subtype.mp h0)
   have h1':B.curves.length p.val.2.val≤T:=
    (B.curves.mem_short T _).mp (Finset.mem_subtype.mp h1)
   obtain ⟨hAT,hWT⟩:=intersecting_pair_budget_of_short B p P hA hW T h0' h1'
   exact ⟨P.piece,P.region,P.boundary,hP.trans (congrArg Subtype.val hpY),hAT,hWT⟩
 · intro f g b0 b1 hb0 hb1 hf hg
   have hbd:=intersecting_weighted_sum_bound B hc SP J hJ l T hT C hC hCount f g b0 b1 hb0 hb1 hf hg
   apply hbd.trans
   dsimp only [D]
   gcongr
   linarith

open WP.V5.Stage1.BoundedCarrierCount WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicCusps

/-- The finite actual union-carrier pool injects into the ORIGINAL physical
bounded-carrier family via its produced SAME-image witnesses. -/
theorem active_pool_card_le_physical_count (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)
 (l:SL2Lift (sourceDeck B.surface)){n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)
 (SP:SupportingPieceClassics B hc)(T:ℝ)(pool:Finset (CarrierImage B hc SP))
 (hPool:∀Y∈pool,∃(P:IntrinsicPiece B)(_RP:IntrinsicRegionData B P)(_BP:IntrinsicBoundaryData B P),
   P.point '' intrinsicInterior P.model=Y.val ∧
   P.model.surface.area univ≤ENNReal.ofReal (4*T) ∧boundaryLength P.boundary≤4*T):
 pool.card≤Nat.card (PhysicalBoundedCarrier B hc SP (4*T) (4*T)):=by
 let :Finite (PhysicalBoundedCarrier B hc SP (4*T) (4*T)):=
  physicalBoundedCarrier_finite B hc l beta SP (4*T) (4*T)
 let i:{Y:CarrierImage B hc SP//Y∈pool}→PhysicalBoundedCarrier B hc SP (4*T) (4*T):=
  fun Y=>⟨Y.val,hPool Y.val Y.property⟩
 have hi:Function.Injective i:=by
  intro Y Z he
  have hh:=congrArg (fun Q:PhysicalBoundedCarrier B hc SP (4*T) (4*T)=>Q.val) he
  exact Subtype.ext hh
 simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using Nat.card_le_card_of_injective i hi

universe u0 v0 w0 z0
open WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource

/-- A genuine ORIGINAL ambient NS intersecting/coincident second-moment
NN upper bound, uniform before ALL bounded Borel tests. Existing physical
carrier WP count is consumed, not assumed as a new statistics field.
This proves an NN upper estimate; source event Borel/L2 and the disjoint
pair WP law are distinct remaining assembly clauses. -/
theorem actual_intersecting_pair_wp_positive_compact
 {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u0,v0} Psi}
 {H:HyperbolicCurveGeometry.{u0,v0,w0} G}(A:AmbientRealization H)
 (Top:MulticurveTopology.{u0,v0,w0,z0} G H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (T ell U:ℝ)(hT:0≤T)(hell:0<ell)(hLU:ell≤U):
 ∃(C:ℝ)(N0:ℕ),0<C ∧3≤N0 ∧∀(g n:ℕ),WP.Stable g n→N0≤g→
  (n:ℝ)/(g:ℝ)∈Icc ell U→∀(f q:ℝ→ℝ)(b0 b1:ℝ),0≤b0→0≤b1→
  Measurable f→Measurable q→(∀x,|f x|≤b0)→(∀x,|q x|≤b1)→
  (∫⁻X,ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|
    ∂wpProbability G g n)≤ENNReal.ofReal (C*b0*b1*(g:ℝ)):=by
 obtain ⟨D,hD,hModels⟩:=uniform_actual_intersecting_pairs.{u0,w0} T hT
 obtain ⟨K,N0,hK,hN,hCount⟩:=
  WP.V5.Stage1.CarrierCountSource.bounded_physical_carrier_count_source_positive_compact
   A Top hcA W0 S0 (4*T) (4*T) ell U (by positivity) hell hLU
 refine ⟨D*K,N0,mul_pos hD hK,hN,?_⟩
 intro g n hs hNg hRatio f q b0 b1 hb0 hb1 _hfMeas _hqMeas hf hq
 have hAll(X:G.Moduli g n (fun _=>0)):=hModels (A.model g n X) (hcA g n X)
  (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
 choose SP J hPool hBound using hAll
 let beta(X:G.Moduli g n (fun _=>0)):=WP.V5.RawFibre.sourceCuspEquiv W0 g n hs X
 have hCard(X:G.Moduli g n (fun _=>0)):
   (((pairCatalogue (A.model g n X) T).image (J X)).card:ℝ)≤
    (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) (4*T) (4*T)):ℝ):=by
  exact_mod_cast active_pool_card_le_physical_count (A.model g n X) (hcA g n X)
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface) (beta X) (SP X) T _ (hPool X)
 have hp(X:G.Moduli g n (fun _=>0)):
   ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|≤
    ENNReal.ofReal (D*b0*b1)*
     (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) (4*T) (4*T)):ℝ≥0∞):=by
  calc
   _≤ENNReal.ofReal (D*b0*b1*
      (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) (4*T) (4*T)):ℝ)):=
    ENNReal.ofReal_le_ofReal ((hBound X f q b0 b1 hb0 hb1 hf hq).trans
     (mul_le_mul_of_nonneg_left (hCard X) (by positivity)))
   _=_:=by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
 calc
  _≤∫⁻X,ENNReal.ofReal (D*b0*b1)*
     (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) (4*T) (4*T)):ℝ≥0∞)
     ∂wpProbability G g n:=lintegral_mono hp
  _=ENNReal.ofReal (D*b0*b1)*
    ∫⁻X,(Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) (SP X) (4*T) (4*T)):ℝ≥0∞)
      ∂wpProbability G g n:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  _≤ENNReal.ofReal (D*b0*b1)*ENNReal.ofReal (K*(g:ℝ)):=by
   gcongr
   exact hCount g n hs hNg hRatio SP
  _=ENNReal.ofReal ((D*K)*b0*b1*(g:ℝ)):=by
   rw [←ENNReal.ofReal_mul (by positivity)]
   congr 1
   ring

/-- A SAME-source MEASURABLE overlap majorant, chosen BEFORE ALL tests and
amplitudes. This avoids asserting raw pair-event Borel measurability by
choice, and is sufficient to combine with the measurable disjoint cut term. -/
theorem actual_intersecting_pair_measurable_envelope_positive_compact
 {Psi:WP.PsiTheory}{G:WeilPeterssonGeometry.{u0,v0} Psi}
 {H:HyperbolicCurveGeometry.{u0,v0,w0} G}(A:AmbientRealization H)
 (Top:MulticurveTopology.{u0,v0,w0,z0} G H)(hcA:CompleteAmbient A)
 {SB:SourceBundle A hcA}(W0:ClassicalWPSource SB)(S0:ClassicalBorderedSlices W0)
 (T ell U:ℝ)(hT:0≤T)(hell:0<ell)(hLU:ell≤U):
 ∃(C:ℝ)(N0:ℕ),0<C ∧3≤N0 ∧∀(g n:ℕ),WP.Stable g n→N0≤g→
  (n:ℝ)/(g:ℝ)∈Icc ell U→∃E:(G.Moduli g n (fun _=>0))→ℝ≥0∞,
  Measurable E ∧(∫⁻X,E X ∂wpProbability G g n)≤ENNReal.ofReal (C*(g:ℝ)) ∧
  ∀(f q:ℝ→ℝ)(b0 b1:ℝ),0≤b0→0≤b1→
   (∀x,|f x|≤b0)→(∀x,|q x|≤b1)→∀X,
   ENNReal.ofReal |intersectingPairSum (A.model g n X) f q T|≤ENNReal.ofReal (b0*b1)*E X:=by
 obtain ⟨D,hD,hModels⟩:=uniform_actual_intersecting_pairs.{u0,w0} T hT
 obtain ⟨K,N0,hK,hN,hEnv⟩:=
  WP.V5.Stage1.CountEnvelope.bounded_physical_carrier_measurable_envelope_positive_compact
   A Top hcA W0 S0 (4*T) (4*T) ell U (by positivity) hell hLU
 refine ⟨D*K,N0,mul_pos hD hK,hN,?_⟩
 intro g n hs hNg hRatio
 obtain ⟨E,hEM,hEC,hEI⟩:=hEnv g n hs hNg hRatio
 refine ⟨fun X=>ENNReal.ofReal D*E X,measurable_const.mul hEM,?_,?_⟩
 · calc
    _=ENNReal.ofReal D*∫⁻X,E X ∂wpProbability G g n:=lintegral_const_mul _ hEM
    _≤ENNReal.ofReal D*ENNReal.ofReal (K*(g:ℝ)):=
     mul_le_mul le_rfl hEI (by positivity) (by positivity)
    _=ENNReal.ofReal ((D*K)*(g:ℝ)):=by rw [←ENNReal.ofReal_mul hD.le];congr 1;ring
 · intro f q b0 b1 hb0 hb1 hf hq X
   obtain ⟨SP,J,hPool,hBound⟩:=hModels (A.model g n X) (hcA g n X)
     (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
   let beta:=WP.V5.RawFibre.sourceCuspEquiv W0 g n hs X
   have hCard:=active_pool_card_le_physical_count (A.model g n X) (hcA g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface) beta SP T _ hPool
   have hCardR:(((pairCatalogue (A.model g n X) T).image J).card:ℝ)≤
    (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) SP (4*T) (4*T)):ℝ):=by exact_mod_cast hCard
   calc
    _≤ENNReal.ofReal (D*b0*b1)*
      (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) SP (4*T) (4*T)):ℝ≥0∞):=by
     calc
      _≤ENNReal.ofReal (D*b0*b1*
        (Nat.card (PhysicalBoundedCarrier (A.model g n X) (hcA g n X) SP (4*T) (4*T)):ℝ)):=
       ENNReal.ofReal_le_ofReal ((hBound f q b0 b1 hb0 hb1 hf hq).trans
        (mul_le_mul_of_nonneg_left hCardR (by positivity)))
      _=_:=by rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    _≤ENNReal.ofReal (D*b0*b1)*E X:=
     mul_le_mul le_rfl (hEC X SP) (by positivity) (by positivity)
    _=ENNReal.ofReal (b0*b1)*(ENNReal.ofReal D*E X):=by
     rw [show D*b0*b1=D*(b0*b1) by ring,ENNReal.ofReal_mul hD.le]
     ac_rfl

end WP.V5.NSSecond
