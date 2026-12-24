import Papers.WP.Proof.Spectral.Supercritical.BoundaryMeanMass.Geometry
import Papers.WP.Proof.Spectral.Supercritical.OriginalNativeBoundarySlots.Equiv
import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Restriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.Stage1.BoundaryMeanMass
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.ActualCoreMean
open WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.OriginalNativeBoundarySlots MeasureTheory Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _=>0))
  (κ : Fin k→H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance boundaryMassSourceDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance boundaryMassSourceFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "HS₀" => physicalCut_simple A T AC o X κ hκ
local notation "HD₀" => physicalCut_disjoint A T AC o X κ hκ
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀
local notation "HS" => PrimitiveTransport.mappedFiniteCut_simple (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HS₀
local notation "HD" => PrimitiveTransport.mappedFiniteCut_disjoint (BorderedGeometry.surface (A.model g n X)) hc (BorderedGeometry.curves (A.model g n X)) l F₀ HD₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀ HS₀ HD₀


/-- The complete ORIGINAL formal degree is the count of the SAME native
physical boundary circles, and hence is bounded by SAME trimmed mass. -/
theorem original_formal_degree_le_trimmed_mass
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (c : Fin (T.cut o).components) :
    (Fintype.card {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c}:ℝ)≤
      (canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
        ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal := by
  have hcard : Nat.card (ConnectedComponents (ConvexDomain.boundary (pieceGroup l.group F (p c))
      (pieceDomain l.group F (p c))))=
      Fintype.card {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c} :=
    (Nat.card_congr (nativeBoundaryEquiv A T AC Cuts o X κ hκ l c (p c) (hp c) (e c))).trans
      Nat.card_eq_fintype_card
  rw [←hcard]
  apply actual_native_degree_le_trimmed_mass l.group F HS HD (p c) (hp c)
    (source_lift_finite_area (B).surface hc l) b hb0 _ hsmall
  intro a ha
  obtain ⟨d,hd,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hd
  change Classes.length l.group (primitiveEquiv (B).surface hc (B).curves l
    (A.primitiveEquiv g n X (κ i)))<b
  rw [primitiveEquiv_length,A.length_eq]
  exact hb i

/-- Sum EVERY original endpoint core mean with its actual multiplicity.
No boundary-count coefficient remains beyond the true core mass norm. -/
theorem original_endpoint_means_le_full_core_mass
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (a : Fin (T.cut o).components→ℂ) :
    (∑s : Fin k×Fin 2,‖a ((T.cut o).edgeVertex s)‖^2)≤
      ∑c : Fin (T.cut o).components,
        (canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
          ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*‖a c‖^2 := by
  have hs : (∑s : Fin k×Fin 2,‖a ((T.cut o).edgeVertex s)‖^2)=
      ∑c : Fin (T.cut o).components,
        (Fintype.card {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c}:ℝ)*‖a c‖^2 := by
    calc
      _=∑s : (Σc : Fin (T.cut o).components,{s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c}),
          ‖a ((T.cut o).edgeVertex s.2.val)‖^2 :=
        ((Equiv.sigmaFiberEquiv (T.cut o).edgeVertex).sum_comp (fun s=>‖a ((T.cut o).edgeVertex s)‖^2)).symm
      _=∑c : Fin (T.cut o).components,∑_s : {s : Fin k×Fin 2 // (T.cut o).edgeVertex s=c},‖a c‖^2 := by
        rw [Fintype.sum_sigma]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro s _
        rw [s.property]
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [hs]
  exact Finset.sum_le_sum (fun c _=>mul_le_mul_of_nonneg_right
    (original_formal_degree_le_trimmed_mass A T AC Cuts o X κ hκ l p hp e b hb0 hb hsmall c) (sq_nonneg _))

/-- SAME actual ambient L2 means, physical old masked masses and ALL original
formal endpoints. The observation map is the unique genuine linear mean map. -/
theorem actual_endpoint_core_means_mass_bound
    (p : Fin (T.cut o).components→ℍ) (hp : ∀c,p c∈cutOpen l.group F)
    (e : ∀c,SameImageCompletionData (Q (p c) (hp c)) (R c))
    (b : ℝ) (hb0 : 0≤b) (hb : ∀i,H.length (κ i)<b) (hsmall : b≤(2*Real.exp 1)⁻¹)
    (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    (∑s : Fin k×Fin 2,‖ambientCoreMeanMap A T AC o X κ l p hp b u ((T.cut o).edgeVertex s)‖^2)≤
      ∑c : Fin (T.cut o).components,
        (canonicalArea (pieceGroup l.group F (p c)) (pieceDomain l.group F (p c))
          ((closedPieceAmbientMap l.group F (p c)) ⁻¹' actualTrimmedAmbient l.group F b)).toReal*
          ‖ambientCoreMeanMap A T AC o X κ l p hp b u c‖^2 :=
  original_endpoint_means_le_full_core_mass A T AC Cuts o X κ hκ l p hp e b hb0 hb hsmall _

end WP.V5.Stage1.BoundaryMeanMass
