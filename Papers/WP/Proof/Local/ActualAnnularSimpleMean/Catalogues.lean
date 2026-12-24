import Papers.WP.Proof.Local.ActualAnnularSimpleMean.LengthKernel
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Partition

/-! Actual one-edge cuts and the complete simple catalogue. Numerical orbit
classes partition genuine descriptors; no orbitMem is assigned to them. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.TrueCutExpectation WP.Geometry.HyperbolicCusps WP.Critical WP.RandomGeometry

variable (B:BorderedGeometry.{u,v})
def actualSimpleFamily (W:ℝ):Finset B.curves.Primitive :=
 (B.curves.short W).filter (SimpleTrace B)
def actualSimpleSum {M:Type*}[AddCommMonoid M](W:ℝ)(f:ℝ→M):M :=
 ∑gamma∈actualSimpleFamily B W,f (B.curves.length gamma)
lemma mem_actualSimpleFamily (W:ℝ)(gamma:B.curves.Primitive):
 gamma∈actualSimpleFamily B W ↔ B.curves.length gamma≤W ∧ SimpleTrace B gamma:=by
 simp only [actualSimpleFamily,Finset.mem_filter,B.curves.mem_short]
 rfl

def oneWindowEquiv (W:ℝ):Window B 1 W ≃ {gamma:B.curves.Primitive // gamma∈actualSimpleFamily B W} where
 toFun sigma:=⟨sigma.val 0,(mem_actualSimpleFamily B W _).mpr ⟨sigma.property.2.2.2 0,sigma.property.2.1 0⟩⟩
 invFun gamma:=⟨fun _=>gamma.val,fun _ _ _=>Subsingleton.elim _ _,
   (fun _=>((mem_actualSimpleFamily B W _).mp gamma.property).2),
   (fun i j hij=>(hij (Subsingleton.elim _ _)).elim),
   fun _=>((mem_actualSimpleFamily B W _).mp gamma.property).1⟩
 left_inv sigma:=by apply Subtype.ext;funext i;rw [Fin.eq_zero i]
 right_inv _:=rfl

lemma one_window_sum (W:ℝ)(f:ℝ→ℝ≥0∞):
 (∑'sigma:Window B 1 W,f (B.curves.length (sigma.val 0)))=actualSimpleSum B W f:=by
 calc
  _ = ∑'gamma:{gamma:B.curves.Primitive // gamma∈actualSimpleFamily B W},f (B.curves.length gamma.val):=by
   simpa only [oneWindowEquiv,Equiv.coe_fn_mk] using (oneWindowEquiv B W).tsum_eq (fun gamma=>f (B.curves.length gamma.val))
  _ = _ := by
   rw [tsum_fintype]
   exact (Finset.sum_subtype (actualSimpleFamily B W) (fun _=>Iff.rfl) (fun gamma=>f (B.curves.length gamma))).symm

variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)(hcA:CompleteAmbient A)
 (T:MulticurveTopology.{u,v,w,z} G H){g n:ℕ}

theorem actual_catalogue_partition
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
 {r:ℕ}(W:ℝ)(F:(Fin r→ℝ)→ℝ≥0∞)(X:G.Moduli g n (fun _=>0)):
 (∑o:T.Orbit g n r,trueShapeLengthSum A hcA beta (T.cut o) W F X)=
   ∑'sigma:Window (A.model g n X) r W,F (fun e=>(A.model g n X).curves.length (sigma.val e)):=by
 unfold trueShapeLengthSum
 have he : (∑o:T.Orbit g n r,∑'sigma:Window (A.model g n X) r W,
  if Nonempty ((descriptor (A.model g n X) (hcA g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism (T.cut o))
  then F (fun e=>(A.model g n X).curves.length (sigma.val e)) else 0)=
  ∑'sigma:Window (A.model g n X) r W,∑o:T.Orbit g n r,
  if Nonempty ((descriptor (A.model g n X) (hcA g n X)
    (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism (T.cut o))
  then F (fun e=>(A.model g n X).curves.length (sigma.val e)) else 0:=by
   rw [←tsum_fintype (L:=.unconditional (T.Orbit g n r))]
   simpa only [tsum_fintype] using ENNReal.tsum_comm
    (f:=fun o:T.Orbit g n r=>fun sigma:Window (A.model g n X) r W=>
     if Nonempty ((descriptor (A.model g n X) (hcA g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface) (beta X) sigma).Isomorphism (T.cut o))
     then F (fun e=>(A.model g n X).curves.length (sigma.val e)) else 0)
 rw [he]
 apply tsum_congr
 intro sigma
 obtain ⟨o,ho,huniq⟩:=exists_unique_catalogue A T hcA X (beta X) sigma
 rw [Finset.sum_eq_single o]
 · exact ite_eq_left ho
 · intro p _h hp
   exact ite_eq_right (fun hh=>hp (huniq p hh))
 · intro hp
   exact (hp (Finset.mem_univ o)).elim

theorem actual_simple_catalogue_partition
 (beta:∀X:G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
   (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface).group)
 (W:ℝ)(f:ℝ→ℝ≥0∞)(X:G.Moduli g n (fun _=>0)):
 (∑o:T.Orbit g n 1,trueShapeLengthSum A hcA beta (T.cut o) W (fun x=>f (x 0)) X)=
 actualSimpleSum (A.model g n X) W f:=by
 rw [actual_catalogue_partition A hcA T beta]
 exact one_window_sum (A.model g n X) W f

abbrev simpleOrbitIndex (X:G.Moduli g n (fun _=>0)):=
 Σo:T.Orbit g n 1,{gamma:Fin 1→H.Primitive g n X // T.orbitMem o X gamma}
def simpleIndexToCurve (X:G.Moduli g n (fun _=>0)):
 simpleOrbitIndex T X→{gamma:H.Primitive g n X // H.simple gamma}:=
 fun s=>⟨s.2.val 0,T.orbit_simple s.1 X s.2.val s.2.property 0⟩
lemma simpleIndexToCurve_bijective (X:G.Moduli g n (fun _=>0)):
 Function.Bijective (simpleIndexToCurve T X):=by
 constructor
 · rintro ⟨o,gamma⟩ ⟨p,delta⟩ he
   have hv:gamma.val=delta.val:=by
    have h0:gamma.val 0=delta.val 0:=congrArg Subtype.val he
    funext i;rw [Fin.eq_zero i];exact h0
   have hop:o=p:=orbitMem_unique T o p X gamma.val gamma.property (hv ▸ delta.property)
   subst p
   congr 1
   exact Subtype.ext hv
 · rintro ⟨gamma,hgamma⟩
   obtain ⟨o,ho,_⟩:=T.orbit_partition X (fun _:Fin 1=>gamma)
    (fun _ _ _=>Subsingleton.elim _ _) (fun _=>hgamma)
    (fun i j hij=>(hij (Subsingleton.elim _ _)).elim)
   exact ⟨⟨o,⟨fun _=>gamma,ho⟩⟩,Subtype.ext rfl⟩
def simpleIndexEquiv (X:G.Moduli g n (fun _=>0)):
 simpleOrbitIndex T X≃{gamma:H.Primitive g n X // H.simple gamma}:=
 Equiv.ofBijective (simpleIndexToCurve T X) (simpleIndexToCurve_bijective T X)

end WP.V5.AnnularMean
