import Papers.WP.Proof.Local.PairCutCover.Encoding

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
universe u v w z
namespace WP.V5.Stage1.PairCutCover
open WP.External WP.Critical WP.V5.Stage1.RootedCutCover
open scoped Classical BigOperators
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r M : ℕ}

abbrev PairRoots {n r : ℕ} (D : MulticurveCutData n r) (M : ℕ) :=
  {roots : Fin 2→Fin D.components // Eligible D M roots}

/-- ORIGINAL cut classes and ALL ordered eligible root pairs. -/
abbrev OrbitPair (M : ℕ) :=Σo : T.Orbit g n r,PairRoots (T.cut o) M

abbrev CodedOrbit (M : ℕ) :=
  Σt : {t : PairTemplate r M // t.Valid},CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n)

def classTemplate (a : OrbitPair T (g:=g) (n:=n) (r:=r) M) : PairTemplate r M :=
  encode (T.cut a.1) a.2.val a.2.property (T.cut_connected a.1) (orbitRealization T a.1)

def encodeOrbitPair (a : OrbitPair T (g:=g) (n:=n) (r:=r) M) :
    CodedOrbit T (g:=g) (n:=n) (r:=r) M :=
  ⟨⟨classTemplate T a,encode_valid (T.cut a.1) a.2.val a.2.property
    (T.cut_connected a.1) (orbitRealization T a.1) (T.cut_stable a.1)⟩,
    ⟨a.1,⟨rawRealization (T.cut a.1)⟩⟩⟩

@[simp] theorem encodeOrbitPair_original (a : OrbitPair T (g:=g) (n:=n) (r:=r) M) :
    (encodeOrbitPair T a).2.val=a.1 :=rfl

/-- Root order is preserved even when an original cut has symmetries
exchanging two components. No Aut-fixed-root or generic-genus assumption. -/
theorem encodeOrbitPair_injective (M : ℕ) :
    Function.Injective (encodeOrbitPair T (g:=g) (n:=n) (r:=r) (M:=M)) :=by
  rintro ⟨o,roots,hr⟩ ⟨p,other,hs⟩ he
  have hop:=congrArg (fun a : CodedOrbit T (g:=g) (n:=n) (r:=r) M=>a.2.val) he
  change o=p at hop
  subst p
  have harr:=congrArg (fun a : CodedOrbit T (g:=g) (n:=n) (r:=r) M=>fun i=>(a.1.val.roots i).val) he
  have hroot:roots=other:=by
    funext i
    apply (orbitRealization T o).vertices.injective
    apply Fin.ext
    exact congrFun harr i
  subst other
  rfl

/-- The chosen ORIGINAL allocation genuinely has each encoded root's
actual genus and inherited cusp count. Exterior allocations are unrestricted. -/
theorem encodeOrbitPair_allocation (a : OrbitPair T (g:=g) (n:=n) (r:=r) M) :
    ∀i : Fin 2,
      (CutGraphOrbits.allocation T (encodeOrbitPair T a).1.val.skeleton (encodeOrbitPair T a).2).1
        ((encodeOrbitPair T a).1.val.roots i)=(encodeOrbitPair T a).1.val.genus i ∧
      cutCuspHistogram
        (CutGraphOrbits.allocation T (encodeOrbitPair T a).1.val.skeleton (encodeOrbitPair T a).2).2
        ((encodeOrbitPair T a).1.val.roots i)=(encodeOrbitPair T a).1.val.cusps i :=by
  intro i
  constructor <;> rfl

/-- Decoding uses the SAME original realization; every actual ordered root
is recovered, not merely its unordered set or genus/cusp labels. -/
theorem encodeOrbitPair_decode (a : OrbitPair T (g:=g) (n:=n) (r:=r) M) :
    (fun i : Fin 2=>(CutGraphOrbits.realization T (encodeOrbitPair T a).1.val.skeleton
      (encodeOrbitPair T a).2).vertices.symm ((encodeOrbitPair T a).1.val.roots i))=a.2.val :=by
  funext i
  exact (orbitRealization T a.1).vertices.symm_apply_apply (a.2.val i)


/-- Every matched original orbit decodes to a GENUINELY eligible ordered
pair. The target profile sum does not silently introduce arbitrary roots. -/
theorem matched_decode_eligible (t : {t : PairTemplate r M // t.Valid})
    (o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n))
    (hm : ∀i : Fin 2,(CutGraphOrbits.allocation T t.val.skeleton o).1 (t.val.roots i)=t.val.genus i ∧
      cutCuspHistogram (CutGraphOrbits.allocation T t.val.skeleton o).2 (t.val.roots i)=t.val.cusps i) :
    Eligible (T.cut o.val) M
      (fun i=>(CutGraphOrbits.realization T t.val.skeleton o).vertices.symm (t.val.roots i)) :=by
  let R:=CutGraphOrbits.realization T t.val.skeleton o
  refine ⟨R.vertices.symm.injective.comp t.property.2.1,?_,?_⟩
  · intro i
    have hb: (T.cut o.val).boundaryCount (R.vertices.symm (t.val.roots i))=
        (t.val.skeleton.cutData R.genus R.cusps).boundaryCount (t.val.roots i):=by
      have he:=R.isomorphism.boundaryCount_eq (R.vertices.symm (t.val.roots i))
      change (T.cut o.val).boundaryCount (R.vertices.symm (t.val.roots i))=
        (t.val.skeleton.cutData R.genus R.cusps).boundaryCount (R.vertices (R.vertices.symm (t.val.roots i))) at he
      simpa only [Equiv.apply_symm_apply] using he
    change 2*R.genus (t.val.roots i)+(T.cut o.val).boundaryCount (R.vertices.symm (t.val.roots i))≤M+2
    rw [hb,CutSkeleton.boundaryCount_cuspHistogram]
    have hi:=hm i
    change R.genus (t.val.roots i)=t.val.genus i ∧
      cutCuspHistogram R.cusps (t.val.roots i)=t.val.cusps i at hi
    rw [hi.1,hi.2]
    simpa only [add_comm] using t.property.2.2.2.2 i
  · intro e
    obtain ⟨b,i,hbi⟩:=t.property.2.2.1 e
    refine ⟨if R.flip e then b.rev else b,i,?_⟩
    exact (R.isomorphism.symm.edge_eq e b).symm.trans (congrArg R.vertices.symm hbi)

end WP.V5.Stage1.PairCutCover
