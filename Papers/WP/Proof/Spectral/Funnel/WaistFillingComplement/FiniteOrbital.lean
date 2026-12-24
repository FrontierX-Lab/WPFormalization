import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Classification
import Papers.WP.Proof.Spectral.Funnel.NativeSLPrimitive.NativeCoreSLOrbital

noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Spectral.WaistComplement
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.PantsCluster
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.Critical.PantsCluster WP.V5.Local WP.V5.Local.Joint

/-- Literal unoriented primitive contribution, hence denominator sinh rather
than2sinh. Every positive repetition below the physical cutoff is retained. -/
abbrev repeatedPrimitiveWeight (B : BorderedGeometry.{u,v}) (f : ℝ→ℝ) (T : ℝ)
    (gamma : B.curves.Primitive) : ℝ :=
  WP.V5.Spectral.NativeSLPrimitiveProof.repeatedOrbitalTerm f T (B.curves.length gamma)

lemma repetition_zero_above_cutoff (B : BorderedGeometry.{u,v}) (f : ℝ→ℝ) (T : ℝ)
    (gamma : B.curves.Primitive) (hT : T<B.curves.length gamma) :
    repeatedPrimitiveWeight B f T gamma=0 := by
  have hpos := (B.curves.representative gamma).period_pos
  have hfloor : ⌊T/B.curves.length gamma⌋₊=0 :=
    Nat.floor_eq_zero.mpr ((div_lt_one hpos).mpr hT)
  simp [repeatedPrimitiveWeight,WP.V5.Spectral.NativeSLPrimitiveProof.repeatedOrbitalTerm,hfloor]

/-- Full actual finite catalogue, with the waist counted exactly once in the
unoriented convention (twice in the oriented1/(2sinh) convention). Signed f,
all real cutoffs including zero/negative, and all repetitions are retained. -/
theorem actual_filling_plus_waist_eq_full_orbital (hfixed : FixedOpenPantsPi1Target)
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface))
    (P : IntrinsicPiece B) (DP : IntrinsicRegionData B P) (BD : IntrinsicBoundaryData B P)
    (hp : HasPantsTopology P.model) (hb : P.model.boundaries=1)
    (BC : PrimitiveBoundaryClassics P.model P.boundary)
    (LS : BorderedLoopStraighteningClassics P.model P.boundary)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (PP : BorderedPeripheralClassics P.model P.boundary)
    (j : Fin P.model.boundaries) (f : ℝ→ℝ) (T : ℝ) :
    (∑gamma∈(P.model.curves.short T).filter (FullFilling P.model P.boundary),
      repeatedPrimitiveWeight P.model f T gamma)+
      repeatedPrimitiveWeight P.model f T (P.boundary.curve j)=
      WP.V5.Spectral.NativeSLPrimitiveProof.nativeFullOrbital P.model.curves f T := by
  classical
  change _ = ∑gamma∈P.model.curves.short T,repeatedPrimitiveWeight P.model f T gamma
  have hfilter : (P.model.curves.short T).filter (FullFilling P.model P.boundary)=
      (P.model.curves.short T).erase (P.boundary.curve j) := by
    ext gamma
    rw [Finset.mem_filter,Finset.mem_erase,
      actual_pants_fullFilling_iff_nonwaist hfixed B hc l P DP BD hp hb BC LS J PC PP gamma j]
    exact and_comm
  rw [hfilter]
  by_cases hj : P.boundary.curve j∈P.model.curves.short T
  · exact Finset.sum_erase_add _ _ hj
  · rw [Finset.erase_eq_self.mpr hj]
    have hT : T<P.model.curves.length (P.boundary.curve j) :=
      lt_of_not_ge (fun h=>hj ((P.model.curves.mem_short T _).mpr h))
    rw [repetition_zero_above_cutoff P.model f T _ hT,add_zero]

end WP.V5.Spectral.WaistComplement
