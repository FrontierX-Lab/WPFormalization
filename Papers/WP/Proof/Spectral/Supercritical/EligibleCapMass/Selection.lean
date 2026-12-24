import Papers.WP.Proof.Spectral.Supercritical.EligibleCapMass.Probability
import Papers.WP.Proof.RandomGeometry.GeneralPlanarMixedFactorialCount
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCurveTypes

/-! The actual complete eligible waist catalogue, and pointwise domination
of every selected eligible original primitive set by the SAME mass budget. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.EligibleCapMass
open Set Filter MeasureTheory WP.External WP.RandomGeometry WP.V5.DenseGeometry
open scoped ENNReal _root_.Topology Classical
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
    (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}

/-- All actual eligible unoriented planar waists, each original type exactly
once. This is a finite original geodesic catalogue, not a retained-cut field. -/
def eligibleWaistCatalog (X:G.Moduli g n (fun _=>0))(tau:ℝ):Finset (H.Primitive g n X):=
  (Finset.range (n-1)).biUnion (fun j=>H.shortPlanar X (j+2) (physicalP*tau*((j:ℝ)+1)))

lemma mem_eligibleWaistCatalog (X:G.Moduli g n (fun _=>0))(tau:ℝ)(gamma:H.Primitive g n X):
    gamma∈eligibleWaistCatalog H X tau↔IsPlanarPrimitive H gamma ∧
      H.length gamma≤physicalP*tau*((planarPrimitiveCuspType H gamma:ℝ)-1):=by
  constructor
  · intro h
    obtain ⟨j,hj,hgamma⟩:=Finset.mem_biUnion.mp h
    rcases (H.mem_shortPlanar X (j+2) _ gamma).mp hgamma with ⟨hlen,hside⟩
    have hp:IsPlanarPrimitive H gamma:=by obtain ⟨S,hS,_⟩:=hside;exact ⟨S,hS⟩
    have hm:planarPrimitiveCuspType H gamma=j+2:=((planarPrimitiveCuspType_spec H gamma (j+2)).mpr hside).2
    refine ⟨hp,?_⟩
    rw [hm]
    convert hlen using 1; push_cast; ring
  · rintro ⟨hp,hlen⟩
    have hlo:=planarPrimitiveCuspType_ge_two H gamma hp
    have hhi:=planarPrimitiveCuspType_le_cusps H gamma hp
    apply Finset.mem_biUnion.mpr
    refine ⟨planarPrimitiveCuspType H gamma-2,Finset.mem_range.mpr (by omega),?_⟩
    apply (H.mem_shortPlanar X _ _ gamma).mpr
    have he:planarPrimitiveCuspType H gamma-2+2=planarPrimitiveCuspType H gamma:=by omega
    rw [he]
    refine ⟨?_,(planarPrimitiveCuspType_spec H gamma _).mp ⟨hp,rfl⟩⟩
    convert hlen using 1
    rw [Nat.cast_sub hlo]
    push_cast
    ring

lemma eligibleWaistCatalog_area_sum (X:G.Moduli g n (fun _=>0))(tau:ℝ):
    2*Real.pi*(∑gamma∈eligibleWaistCatalog H X tau,((planarPrimitiveCuspType H gamma:ℝ)-1))=
      eligibleCapAreaBudget H X tau:=by
  unfold eligibleWaistCatalog
  rw [Finset.sum_biUnion]
  · unfold eligibleCapAreaBudget
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>((j:ℝ)+1)*(H.planarCount X (j+2) (physicalP*tau*((j:ℝ)+1)):ℝ)) (n-1)]
    apply Finset.sum_congr rfl
    intro j _
    have hm:∀gamma∈H.shortPlanar X (j+2) (physicalP*tau*((j:ℝ)+1)),
        planarPrimitiveCuspType H gamma=j+2:=by
      intro gamma hgamma
      exact H.planarLabels_card gamma _ _ hgamma
    calc
      _=∑_gamma∈H.shortPlanar X (j+2) (physicalP*tau*((j:ℝ)+1)),((j:ℝ)+1):=by
        apply Finset.sum_congr rfl
        intro gamma hgamma
        rw [hm gamma hgamma]
        push_cast
        ring
      _=((j:ℝ)+1)*(H.planarCount X (j+2) (physicalP*tau*((j:ℝ)+1)):ℝ):=by
        rw [Finset.sum_const,nsmul_eq_mul,H.planarCount_eq_card,mul_comm]
  · intro j hj k hk hjk
    exact shortPlanar_different_type_disjoint H X _ _ (by omega) _ _

/-- Genuine deterministic selection bound on the original primitive set.
A later cut supplier must prove its own physical eligibility and actual area
identification; neither is made a source field here. -/
theorem selected_eligible_waist_area_le (X:G.Moduli g n (fun _=>0))(tau:ℝ)
    (F:Finset (H.Primitive g n X))
    (hF:∀gamma∈F,IsPlanarPrimitive H gamma ∧
      H.length gamma≤physicalP*tau*((planarPrimitiveCuspType H gamma:ℝ)-1)):
    2*Real.pi*(∑gamma∈F,((planarPrimitiveCuspType H gamma:ℝ)-1))≤eligibleCapAreaBudget H X tau:=by
  rw [←eligibleWaistCatalog_area_sum H X tau]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro gamma hgamma
    exact (mem_eligibleWaistCatalog H X tau gamma).mpr (hF gamma hgamma)
  · intro gamma hgamma _
    have h:=(mem_eligibleWaistCatalog H X tau gamma).mp hgamma
    have hm:=planarPrimitiveCuspType_ge_two H gamma h.1
    have hh:(2:ℝ)≤planarPrimitiveCuspType H gamma:=by exact_mod_cast hm
    linarith

end WP.V5.Stage1.EligibleCapMass
