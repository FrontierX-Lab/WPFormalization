import Papers.WP.Proof.Local.RootedCutCover.OrbitEncoding

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v w z
namespace WP.V5.Stage1.RootedCutCover
open WP.External WP.Critical WP.V5.Stage1.CarrierCount
open scoped Classical ENNReal BigOperators
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r M : ℕ}

/-- The fixed-template mask is the ORIGINAL allocation at its named root.
The exterior genera and ALL original cusp labels remain summed over. -/
def templateWeight (t : {t : RootTemplate r M // t.Valid})
    (v : T.Orbit g n r → ℝ≥0∞)
    (o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n)) : ℝ≥0∞ :=
  if (CutGraphOrbits.allocation T t.val.skeleton o).1 t.val.root=t.val.genus ∧
    cutCuspHistogram (CutGraphOrbits.allocation T t.val.skeleton o).2 t.val.root=t.val.cuspCount
  then v o.val else 0

/-- Actual eligible-root multiplicity is covered by a finite list of bounded
normal skeletons, each with the complete ORIGINAL graph-orbit sum. No bound
on the number of g,n-dependent cut classes is assumed. -/
theorem eligible_orbit_weight_le_template_sum (M : ℕ) (v : T.Orbit g n r → ℝ≥0∞) :
    (∑' a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M, v a.1) ≤
      ∑' t : {t : RootTemplate r M // t.Valid},
        ∑' o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
          templateWeight T t v o := by
  let F : CodedOrbit T (g:=g) (n:=n) (r:=r) M → ℝ≥0∞ :=
    fun a => templateWeight T a.1 v a.2
  have he (a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M) :
      F (encodeOrbitRoot T a)=v a.1 := by
    dsimp only [F,templateWeight]
    rw [ite_eq_left (encodeOrbitRoot_allocation T a),encodeOrbitRoot_original]
  calc
    _ = ∑' a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M,
        F (encodeOrbitRoot T a) := tsum_congr fun a => (he a).symm
    _ ≤ ∑' a : CodedOrbit T (g:=g) (n:=n) (r:=r) M,F a :=
      ENNReal.tsum_comp_le_tsum_of_injective (encodeOrbitRoot_injective T M) F
    _ = _ := ENNReal.tsum_sigma' F

/-- Finite-cardinal form of the SAME actual-root count. -/
theorem eligible_card_weight_le_template_sum (M : ℕ) (v : T.Orbit g n r → ℝ≥0∞) :
    (∑' o : T.Orbit g n r, ((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*v o) ≤
      ∑' t : {t : RootTemplate r M // t.Valid},
        ∑' o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
          templateWeight T t v o := by
  have hc (o : T.Orbit g n r) :
      (∑' _c : {c : Fin (T.cut o).components // c∈eligibleRoots (T.cut o) M},v o) =
        ((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*v o := by
    rw [tsum_fintype]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    congr 1
    exact_mod_cast Fintype.card_coe (eligibleRoots (T.cut o) M)
  calc
    _ = ∑' a : EligibleOrbitRoot T (g:=g) (n:=n) (r:=r) M,v a.1 := by
      rw [ENNReal.tsum_sigma']
      exact tsum_congr fun o => (hc o).symm
    _ ≤ _ := eligible_orbit_weight_le_template_sum T M v

end WP.V5.Stage1.RootedCutCover
