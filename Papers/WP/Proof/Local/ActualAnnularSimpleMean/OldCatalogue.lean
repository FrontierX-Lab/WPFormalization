import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Catalogues

/-! The old numerical catalogue's complete one-edge curve sum. This lemma
uses only its own classical partition, separately from actual descriptors. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
universe u v w z
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace WP.V5.AnnularMean
open WP.External WP.Critical WP.V5.Stage1.SimpleFirstMean
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(T:MulticurveTopology.{u,v,w,z} G H){g n:ℕ}

/-- Every simple curve appears exactly once, with its physical length. -/
theorem old_simple_catalogue (X:G.Moduli g n (fun _=>0))(W:ℝ)(f:ℝ→ℝ≥0∞):
 (∑o:T.Orbit g n 1,T.orbitSum o (fun x=>cutLengthTest 1 W x*f (x 0)) X)=
 simpleSum H X W f:=by
 let S:Set {gamma:H.Primitive g n X // H.simple gamma}:={gamma|H.length gamma.val≤W}
 let e:S≃{gamma:H.Primitive g n X //gamma∈shortSimpleFamily H X W}:=
  {toFun:=fun gamma=>⟨gamma.val.val,Finset.mem_filter.mpr
    ⟨(H.mem_shortPrimitive X W _).mpr gamma.property,gamma.val.property⟩⟩
   invFun:=fun gamma=>⟨⟨gamma.val,(Finset.mem_filter.mp gamma.property).2⟩,
    (H.mem_shortPrimitive X W _).mp (Finset.mem_filter.mp gamma.property).1⟩
   left_inv:=fun _=>rfl
   right_inv:=fun _=>rfl}
 calc
  _ = ∑'s:simpleOrbitIndex T X,(Iic W).indicator f (H.length (s.2.val 0)):=by
   rw [ENNReal.tsum_sigma',tsum_fintype]
   apply Finset.sum_congr rfl
   intro o _ho
   apply tsum_congr
   intro gamma
   have he:(fun i:Fin 1=>H.length (gamma.val i))∈cutLengthBox 1 W ↔ H.length (gamma.val 0)≤W:=by
    constructor
    · exact fun hh=>hh.2 0
    · intro hh
      constructor
      · exact fun i=>(H.length_pos _).le
      · intro i;rw [Fin.eq_zero i];exact hh
   simp only [cutLengthTest]
   by_cases hh:H.length (gamma.val 0)≤W
   · rw [indicator_of_mem (he.mpr hh),one_mul,indicator_of_mem (show H.length (gamma.val 0)∈Iic W from hh)]
   · rw [indicator_of_notMem (fun h=>hh (he.mp h)),zero_mul,indicator_of_notMem (show H.length (gamma.val 0)∉Iic W from hh)]
  _ = ∑'gamma:{gamma:H.Primitive g n X // H.simple gamma},
    (Iic W).indicator f (H.length gamma.val):=
   (simpleIndexEquiv T X).tsum_eq (fun gamma=>(Iic W).indicator f (H.length gamma.val))
  _ = ∑'gamma:{gamma:H.Primitive g n X // H.simple gamma},
    S.indicator (fun gamma=>f (H.length gamma.val)) gamma:=by
   apply tsum_congr;intro gamma
   by_cases hh:H.length gamma.val≤W <;> simp [Set.indicator,S,hh]
  _ = ∑'gamma:S,f (H.length gamma.val.val):=
   (tsum_subtype S (fun gamma=>f (H.length gamma.val))).symm
  _ = ∑'gamma:{gamma:H.Primitive g n X //gamma∈shortSimpleFamily H X W},f (H.length gamma.val):=
   e.tsum_eq (fun gamma=>f (H.length gamma.val))
  _ = _:=by
   rw [tsum_fintype]
   exact (Finset.sum_subtype (shortSimpleFamily H X W) (fun _=>Iff.rfl) (fun gamma=>f (H.length gamma))).symm

end WP.V5.AnnularMean
